/-
  Wave-3B Placed & Unaddressed 1-Hole Focusing, Persistent Place-Derivation Traces,
  & Unsized `&mut [T]` Companion Focusing (`Aeneas.IrisWP.OwnStatePlaceHole`).

  Round-2 hardened companion over `OwnStatePlaceHoleCore` (zero edits to locked `M47`
  upstream `.olean`s):
  - **Section 1**: `NonPackedTy` alignment extraction, list/path split helpers, and
      `Box<T>` (`PolyTyDef.Box` and `adt.isBox = true`) `stackSlotTok` heap-bounds extraction.
  - **Section 2** (`[P1-1]`, `[P1-2]`): Placed 1-hole focusing (`OwnLocalHole_focus_acc` and
      `OwnLocalHole_focus_acc_any`) over constrained `SymTyAppCompat env`, exposing exact
      `(repl : LLBCVal → LLBCVal)`, `OwnValCtxShape`, and persistent `SymCtxPlaceTrace`.
  - **Section 3** (`[P1-1]`, `[P1-2]`): Unaddressed (`ownNoAddr`) 1-hole focusing
      (`OwnValNoAddr_hole_acc` and `OwnValNoAddr_hole_acc_any`) with `SymCtxOptPlaceTrace`,
      plus sized `OwnAnonPolySlot_borrowMut_extract`.
  - **Section 4** (`[P2-1]`): Unsized `&mut [T]` companion helpers
      (`OwnAnonPolySlot_borrowMut_unsized_extract`, `SymCtxTargetsSliceMut`,
      `OwnUnsizedSliceBorrow_elem_focus_acc`, and `OwnUnsizedSliceBorrow_elem_focus_acc_of_hi`).
  - **Section 5** (`[P3]`): Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.OwnStatePlaceHoleCore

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

/-! ## Section 1: `NonPackedTy` Alignment, List Helpers, & `Box` Heap-Inbounds Extraction -/

section AlignmentAndBoxHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}

private theorem evalOwnPlace_struct_aligned_of_nonPacked (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sizedFields : List (Offset × _root_.MiniRust.Ty)} {head : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (htup : rty.ty = .Tuple sizedFields head none)
    (hnp : NonPackedTy T rty.ty = true)
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = sizedFields.length ∧ vs.length = fields.length) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.tuple vs) ⊢@{IProp GF}
      ⌜tupleFieldsAligned T p sizedFields = true⌝ := by
  by_cases hal : tupleFieldsAligned T p sizedFields = true
  · iintro _; ipureintro; exact hal
  · have hfal : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr hal
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
    conv => lhs; unfold evalOwnPlacePoly
    have h2 : sizedFields.length = fields.length := hlen.1.symm.trans hlen.2
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC,
      htup, Bool.false_eq_true, ↓reduceIte, hlen.1, h2, List.length_map, beq_self_eq_true,
      Bool.and_self, hfal]
    iintro ⟨%mvs, _, Hpts, _⟩
    icases live_place_pts_tuple_aligned pc.env p (.own 1) (.Tuple mvs) sizedFields head $$ Hpts with %hhead
    ipureintro
    have hal' := tupleFieldsAligned_of_nonPacked T p sizedFields head (htup ▸ hnp) hhead
    rw [hal'] at hal; exact absurd rfl hal

private theorem evalOwnPlace_enum_splittable_of_nonPacked (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator}
    {size : Size} {align : Align}
    {d : Int} {vName : String} {vFields : List PolyTyId} {var : Variant}
    {vSized : List (Offset × _root_.MiniRust.Ty)} {vHead : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Enum variants)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (henum : rty.ty = .Enum vmap dt disc size align)
    (hnp : NonPackedTy T rty.ty = true)
    (hvf : variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields))
    (hvm : vmap.get d = some var)
    (hvty : var.ty = _root_.MiniRust.Ty.Tuple vSized vHead none)
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = vSized.length ∧ vs.length = vFields.length) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.variant d vs) ⊢@{IProp GF}
      ⌜intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true ∧
        tupleFieldsAligned T p vSized = true⌝ := by
  by_cases hsp : (intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
      tupleFieldsAligned T p vSized) = true
  · iintro _; ipureintro; exact Bool.and_eq_true _ _ |>.mp hsp
  · have hfal : (intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) &&
        tupleFieldsAligned T p vSized) = false := Bool.eq_false_iff.mpr hsp
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
    conv => lhs; unfold evalOwnPlacePoly
    have h2 : vSized.length = vFields.length := hlen.1.symm.trans hlen.2
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC,
      henum, hvf, hvm, hvty, Bool.false_eq_true, ↓reduceIte, hlen.1, h2, List.length_map,
      beq_self_eq_true, Bool.and_self, hfal]
    iintro ⟨%mvs, _, Hpts, _⟩
    icases live_place_pts_enum_aligned pc.env p (.own 1) (.Variant d (.Tuple mvs))
      vmap dt disc size align $$ Hpts with %hal
    ipureintro
    have hok := enumVariant_splittable_of_nonPacked T p vmap dt disc size align d var vSized vHead
      (henum ▸ hnp) hal hvm hvty
    exact absurd hok hsp

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oph_tupleFieldsAligned_getElem? {p : MrPlace}
    {fields : List (Offset × _root_.MiniRust.Ty)}
    {i : Nat} {off : Offset} {fty : _root_.MiniRust.Ty} {subSz : Size} {subAl : Align}
    (hal : tupleFieldsAligned T p fields = true)
    (hfi : fields[i]? = some (off, fty))
    (hlay : fty.layout? T = some (.Sized subSz subAl)) :
    subAl.isAligned (p.ptr.thin_pointer.addr + off.bytes) = true := by
  have h1 := List.all_eq_true.mp hal (off, fty) (List.mem_of_getElem? hfi)
  simpa [hlay] using h1

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oph_array_elem_aligned {al : Align} {elemSz : Size} {addr : Int} (i : Nat)
    (hal_el : al.isAligned elemSz.bytes = true)
    (hal_base : al.isAligned addr = true) :
    al.isAligned (addr + (⟨i * elemSz.raw⟩ : Offset).bytes) = true := by
  simp only [Align.isAligned, beq_iff_eq] at hal_el
  have hdvd_el : al.bytes ∣ elemSz.bytes := Int.dvd_of_emod_eq_zero hal_el
  have hoff_eq : (⟨i * elemSz.raw⟩ : Offset).bytes = (i : Int) * elemSz.bytes := by
    simp [Size.bytes, Int.natCast_mul]
  rw [hoff_eq]
  exact Align.isAligned_add_of_dvd hal_base (Int.dvd_mul_of_dvd_right hdvd_el)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ovs_split_list_eq {α : Type} {xs : List α} {i : Nat} {x : α}
    (hget : xs[i]? = some x) :
    ∃ pre post, xs = pre ++ x :: post ∧ pre.length = i := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hget
  refine ⟨xs.take i, xs.drop (i + 1), ?_, by simp [Nat.min_eq_left (Nat.le_of_lt hlt)]⟩
  have hsp := List.take_append_drop i xs
  conv => lhs; rw [← hsp]
  rw [List.drop_eq_getElem_cons hlt]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ovs_plug_not_outer_of_ne_hole {C : SymValCtx} {v_hole : SymVal}
    (hne : C ≠ .hole) (hns : C.insideLoanShr = false) :
    ∀ t ℓ σ snap, C.plug v_hole ≠ .bot t ∧ C.plug v_hole ≠ .loanMut ℓ t ∧
      C.plug v_hole ≠ .ignored t ∧ C.plug v_hole ≠ .sym σ t ∧
      C.plug v_hole ≠ .symB σ t ∧ C.plug v_hole ≠ .loanShr ℓ snap := by
  intro t ℓ σ snap
  cases C with
  | hole => exact absurd rfl hne
  | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
  | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ | box _ | borrowMut _ _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; cases h)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oph_box_place_eq {p' : MrPlace} {bid : AllocId}
    (hprov : p'.ptr.thin_pointer.provenance = some (bid, ()))
    (hmeta : p'.ptr.metadata = none)
    (halg : p'.aligned = true) :
    ({ ptr := ({ addr := p'.ptr.thin_pointer.addr, provenance := some (bid, ()) } :
        ThinPointer (BasicProvenance Unit)).widen none,
       aligned := true } : MrPlace) = p' := by
  rcases p' with ⟨⟨⟨addr, prov⟩, meta_p⟩, alg⟩
  dsimp only at hprov hmeta halg
  subst hprov; subst hmeta; subst halg; rfl

private theorem evalTyAppPreds_box_acc_own_trace (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty rty_c : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (hrc : TyApp.resolve? T pc κ (.poly inner tyApps cArgs trArgs) false 64 = .ok rty_c)
    (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.box p' inner_v) ⊢@{IProp GF}
      ∃ (bid : AllocId) (sz : Size) (al : Align),
        ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p'.ptr.metadata = none ∧ p'.aligned = true ∧
          0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
          rty_c.ty.layout? T = some (.Sized sz al)⌝ ∗
        alloc_info (T := T) bid .Heap p'.ptr.thin_pointer.addr sz al ∗
        live_place_inbounds T p' sz ∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' inner_v ∗
        (∀ u, (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' u -∗
          (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.box p' u)) := by
  rw [evalTyAppPreds_poly_ownPlace_box κ hres hrl htrs hgp γt p p' inner_v]
  iintro ⟨%bid, %sz, %al, %hpure, Hpts, Htok, Hin⟩
  have hlay_c : rty_c.ty.layout? T = some (.Sized sz al) := by
    have hm := hpure.2.2.2.2.2; rw [hrc] at hm; exact hm
  icases stackSlotTok_extract_info bid .Heap p'.ptr.thin_pointer.addr sz al $$ Htok with ⟨Htok, #Hinfo⟩
  icases stackSlotTok_to_live_place_inbounds bid .Heap p'.ptr.thin_pointer.addr sz al $$ Htok with
    ⟨Htok, #Hlive⟩
  iexists bid, sz, al
  isplitr
  · ipureintro; exact ⟨hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2.1, hpure.2.2.2.2.1, hlay_c⟩
  isplitr; · iexact Hinfo
  isplitr
  · iapply (ovs_eq_entails (congrArg (fun q => live_place_inbounds T q sz)
      (oph_box_place_eq hpure.1 hpure.2.1 hpure.2.2.1))) $$ Hlive
  isplitl [Hin]; · iexact Hin
  iintro %u Hu
  rw [evalTyAppPreds_poly_ownPlace_box κ hres hrl htrs hgp γt p p' u]
  iexists bid, sz, al
  isplitr [Hpts Htok Hu]; · { ipureintro; exact hpure }
  iframe Hpts Htok Hu

private theorem evalTyAppPreds_adtBox_acc_own_trace (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty rty_c : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none) (hbox : adt.isBox = true) (ht0 : tArgs[0]? = some inner)
    (hrc : TyApp.resolve? T pc κ (.poly inner tyApps cArgs trArgs) false 64 = .ok rty_c)
    (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.box p' inner_v) ⊢@{IProp GF}
      ∃ (bid : AllocId) (sz : Size) (al : Align),
        ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p'.ptr.metadata = none ∧ p'.aligned = true ∧
          0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
          rty_c.ty.layout? T = some (.Sized sz al)⌝ ∗
        alloc_info (T := T) bid .Heap p'.ptr.thin_pointer.addr sz al ∗
        live_place_inbounds T p' sz ∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' inner_v ∗
        (∀ u, (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' u -∗
          (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.box p' u)) := by
  rw [evalTyAppPreds_poly_ownPlace_adtBox κ hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0
    γt p p' inner_v]
  iintro ⟨%bid, %sz, %al, %hpure, Hpts, Htok, Hin⟩
  have hlay_c : rty_c.ty.layout? T = some (.Sized sz al) := by
    have hm := hpure.2.2.2.2.2; rw [hrc] at hm; exact hm
  icases stackSlotTok_extract_info bid .Heap p'.ptr.thin_pointer.addr sz al $$ Htok with ⟨Htok, #Hinfo⟩
  icases stackSlotTok_to_live_place_inbounds bid .Heap p'.ptr.thin_pointer.addr sz al $$ Htok with
    ⟨Htok, #Hlive⟩
  iexists bid, sz, al
  isplitr
  · ipureintro; exact ⟨hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2.1, hpure.2.2.2.2.1, hlay_c⟩
  isplitr; · iexact Hinfo
  isplitr
  · iapply (ovs_eq_entails (congrArg (fun q => live_place_inbounds T q sz)
      (oph_box_place_eq hpure.1 hpure.2.1 hpure.2.2.1))) $$ Hlive
  isplitl [Hin]; · iexact Hin
  iintro %u Hu
  rw [evalTyAppPreds_poly_ownPlace_adtBox κ hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0
    γt p p' u]
  iexists bid, sz, al
  isplitr [Hpts Htok Hu]; · { ipureintro; exact hpure }
  iframe Hpts Htok Hu

private theorem evalTyAppPreds_box_acc_ownNoAddr_trace (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty rty_c : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (hrc : TyApp.resolve? T pc κ (.poly inner tyApps cArgs trArgs) false 64 = .ok rty_c)
    (γt : LLBCThreadId) (p' : MrPlace) (inner_v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.box p' inner_v) ⊢@{IProp GF}
      ∃ (bid : AllocId) (sz : Size) (al : Align),
        ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p'.ptr.metadata = none ∧ p'.aligned = true ∧
          0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
          rty_c.ty.layout? T = some (.Sized sz al)⌝ ∗
        alloc_info (T := T) bid .Heap p'.ptr.thin_pointer.addr sz al ∗
        live_place_inbounds T p' sz ∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' inner_v ∗
        (∀ u, (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' u -∗
          (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.box p' u)) := by
  rw [evalTyAppPreds_poly_ownNoAddr_box κ hres hrl htrs hgp γt p' inner_v]
  iintro ⟨%bid, %sz, %al, %hpure, Htok, Hin⟩
  have hlay_c : rty_c.ty.layout? T = some (.Sized sz al) := by
    have hm := hpure.2.2.2.2.2; rw [hrc] at hm; exact hm
  icases stackSlotTok_extract_info bid .Heap p'.ptr.thin_pointer.addr sz al $$ Htok with ⟨Htok, #Hinfo⟩
  icases stackSlotTok_to_live_place_inbounds bid .Heap p'.ptr.thin_pointer.addr sz al $$ Htok with
    ⟨Htok, #Hlive⟩
  iexists bid, sz, al
  isplitr
  · ipureintro; exact ⟨hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2.1, hpure.2.2.2.2.1, hlay_c⟩
  isplitr; · iexact Hinfo
  isplitr
  · iapply (ovs_eq_entails (congrArg (fun q => live_place_inbounds T q sz)
      (oph_box_place_eq hpure.1 hpure.2.1 hpure.2.2.1))) $$ Hlive
  isplitl [Hin]; · iexact Hin
  iintro %u Hu
  rw [evalTyAppPreds_poly_ownNoAddr_box κ hres hrl htrs hgp γt p' u]
  iexists bid, sz, al
  isplitr [Htok Hu]; · { ipureintro; exact hpure }
  iframe Htok Hu

private theorem evalTyAppPreds_adtBox_acc_ownNoAddr_trace (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty rty_c : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none) (hbox : adt.isBox = true) (ht0 : tArgs[0]? = some inner)
    (hrc : TyApp.resolve? T pc κ (.poly inner tyApps cArgs trArgs) false 64 = .ok rty_c)
    (γt : LLBCThreadId) (p' : MrPlace) (inner_v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.box p' inner_v) ⊢@{IProp GF}
      ∃ (bid : AllocId) (sz : Size) (al : Align),
        ⌜p'.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p'.ptr.metadata = none ∧ p'.aligned = true ∧
          0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
          rty_c.ty.layout? T = some (.Sized sz al)⌝ ∗
        alloc_info (T := T) bid .Heap p'.ptr.thin_pointer.addr sz al ∗
        live_place_inbounds T p' sz ∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' inner_v ∗
        (∀ u, (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' u -∗
          (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.box p' u)) := by
  rw [evalTyAppPreds_poly_ownNoAddr_adtBox κ hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0
    γt p' inner_v]
  iintro ⟨%bid, %sz, %al, %hpure, Htok, Hin⟩
  have hlay_c : rty_c.ty.layout? T = some (.Sized sz al) := by
    have hm := hpure.2.2.2.2.2; rw [hrc] at hm; exact hm
  icases stackSlotTok_extract_info bid .Heap p'.ptr.thin_pointer.addr sz al $$ Htok with ⟨Htok, #Hinfo⟩
  icases stackSlotTok_to_live_place_inbounds bid .Heap p'.ptr.thin_pointer.addr sz al $$ Htok with
    ⟨Htok, #Hlive⟩
  iexists bid, sz, al
  isplitr
  · ipureintro; exact ⟨hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2.1, hpure.2.2.2.2.1, hlay_c⟩
  isplitr; · iexact Hinfo
  isplitr
  · iapply (ovs_eq_entails (congrArg (fun q => live_place_inbounds T q sz)
      (oph_box_place_eq hpure.1 hpure.2.1 hpure.2.2.1))) $$ Hlive
  isplitl [Hin]; · iexact Hin
  iintro %u Hu
  rw [evalTyAppPreds_poly_ownNoAddr_adtBox κ hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0
    γt p' u]
  iexists bid, sz, al
  isplitr [Htok Hu]; · { ipureintro; exact hpure }
  iframe Htok Hu

private theorem ovs_ownValLoanFrac_variant_disc_eq
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (tid : TypeDeclId) (vid : VariantId) (disc d' : Int)
    (fs : List SymVal) (rs : List RegionVar) (ts : List SymTy) (cs : List Int)
    (trs : List SymTraitRef) (vs : List LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.variant tid vid disc fs) (.adt tid rs ts cs trs)
      (.variant d' vs) ⊢@{IProp GF} ⌜disc = d'⌝ := by
  by_cases hd : disc = d'
  · iintro _; ipureintro; exact hd
  · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
    simp [beq_false_of_ne hd]; iintro %hf; ipureintro; exact False.elim hf

private theorem ovs_ownValLoanFrac_tuple_of_not_tuple
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (fs : List SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hnot_pat : ∀ base pat, τ ≠ .pattern base pat)
    (hnot_v : ∀ vs, v_llbc ≠ .tuple vs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.tuple fs) τ v_llbc ⊢@{IProp GF} ⌜False⌝ := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
  cases τ with
  | pattern base pat => exact absurd rfl (hnot_pat base pat)
  | tuple _ | adt _ _ _ _ _ =>
    cases v_llbc with
    | tuple vs => exact absurd rfl (hnot_v vs)
    | _ => iintro %hf; ipureintro; exact hf
  | _ => iintro %hf; ipureintro; exact hf

private theorem ovs_ownValLoanFrac_variant_of_not_variant
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (tid : TypeDeclId) (vid : VariantId) (disc : Int)
    (fs : List SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hnot_pat : ∀ base pat, τ ≠ .pattern base pat)
    (hnot_v : ∀ d vs, v_llbc ≠ .variant d vs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.variant tid vid disc fs) τ v_llbc ⊢@{IProp GF} ⌜False⌝ := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
  cases τ with
  | pattern base pat => exact absurd rfl (hnot_pat base pat)
  | adt _ _ _ _ _ =>
    cases v_llbc with
    | variant d vs => exact absurd rfl (hnot_v d vs)
    | _ => iintro %hf; ipureintro; exact hf
  | _ => iintro %hf; ipureintro; exact hf

private theorem ovs_ownValLoanFrac_array_of_not_array
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (et : SymTy) (es : List SymVal)
    (τ : SymTy) (v_llbc : LLBCVal)
    (hnot_pat : ∀ base pat, τ ≠ .pattern base pat)
    (hnot_v : ∀ vs, v_llbc ≠ .array vs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.array et es) τ v_llbc ⊢@{IProp GF} ⌜False⌝ := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
  cases τ with
  | pattern base pat => exact absurd rfl (hnot_pat base pat)
  | array _ _ =>
    cases v_llbc with
    | array vs => exact absurd rfl (hnot_v vs)
    | _ => iintro %hf; ipureintro; exact hf
  | _ => iintro %hf; ipureintro; exact hf

private theorem ovs_ownValLoanFrac_box_of_not_box
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (inner : SymVal)
    (τ : SymTy) (v_llbc : LLBCVal)
    (hnot_pat : ∀ base pat, τ ≠ .pattern base pat)
    (hnot_v : ∀ p v, v_llbc ≠ .box p v) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.box inner) τ v_llbc ⊢@{IProp GF} ⌜False⌝ := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
  cases τ with
  | pattern base pat => exact absurd rfl (hnot_pat base pat)
  | box _ =>
    cases v_llbc with
    | box p v => exact absurd rfl (hnot_v p v)
    | _ => iintro %hf; ipureintro; exact hf
  | _ => iintro %hf; ipureintro; exact hf

end AlignmentAndBoxHelpers

/-! ## Section 2: Placed 1-Hole Focusing with `repl`, `OwnValCtxShape`, & `SymCtxPlaceTrace` -/

section PlacedHoleFocusing

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Predicate stating that `SymTy` `τ` is a bare structural container (not `.pattern` and not a
    leaf/opaque type). -/
private def SymTyIsBareContainer (krate : Crate) : SymTy → Prop
  | .tuple (_ :: _) | .array _ _ | .box _ | .ref _ _ .Mut => True
  | .adt id_s rs ts cs trs =>
    (structFieldSymTys? krate id_s rs ts cs trs).isSome = true ∨
      ∃ vid d, (enumVariantFieldSymTys? krate id_s vid d rs ts cs trs).isSome = true
  | _ => False

/-- Wrapper-peeling & leaf-elimination combinator for placed 1-hole focusing (`C ≠ .hole`):
    peels `.typeVar`, `.adtAlias`, `.patternPoly`, and `.patternSym` while transporting
    `SymCtxPlaceTrace` and `OwnValCtxShape`, and eliminates all 7 non-container leaf cases
    from `SymCtxTraversesSized`. -/
private theorem oph_place_focus_peel (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C : SymValCtx} (hne : C ≠ .hole) (hns : C.insideLoanShr = false)
    (p_root : MrPlace) (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal)
    (hbase : ∀ (τ_c : SymTy) (t_c : TyApp),
      SymTyIsBareContainer env.krate τ_c →
      (∀ id vid tyApps cArgs trArgs, t_c = .poly id tyApps cArgs trArgs →
        getPolyTy? pc.bundle id ≠ .ok (.TypeVar 0 vid)) →
      (∀ id tyApps cArgs trArgs declId tArgs cArgs' trArgs' adt inner,
        t_c = .poly id tyApps cArgs trArgs →
        getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
        findAdt? pc.bundle declId = .ok adt → adt.kind ≠ .Alias inner) →
      (∀ id tyApps cArgs trArgs base pat?,
        t_c = .poly id tyApps cArgs trArgs →
        getPolyTy? pc.bundle id ≠ .ok (.Pattern base pat?)) →
      SymCtxTraversesSized env C τ_c →
      SymTyAppCompat env τ_c t_c →
      (evalTyAppPreds env.hκ.toInstCtx t_c).ownPlace γt p_root v_llbc ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ_c v_llbc ⊢@{IProp GF}
      ∃ (t' : TyApp) (p' : MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜SymTyAppCompat env τ_sub t' ∧
          OwnValCtxShape env L S C τ_c v_llbc τ_sub v_sub repl⌝ ∗
        SymCtxPlaceTrace env L C τ_c t_c p_root v_llbc t' p' v_sub ∗
        (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub ∗
        (∀ u, (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' u -∗
          (evalTyAppPreds env.hκ.toInstCtx t_c).ownPlace γt p_root (repl u)) ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ_c v_llbc)
    {τ : SymTy} {t_root : TyApp}
    (hsz : SymCtxTraversesSized env C τ)
    (hcomp : SymTyAppCompat env τ t_root) :
    (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
    ∃ (t' : TyApp) (p' : MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
      ⌜SymTyAppCompat env τ_sub t' ∧
        OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl⌝ ∗
      SymCtxPlaceTrace env L C τ t_root p_root v_llbc t' p' v_sub ∗
      (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub ∗
      (∀ u, (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' u -∗
        (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root (repl u)) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc := by
  have hnoLS : ∀ ℓ C', C ≠ .loanShr ℓ C' := fun ℓ C' h => by
    subst h; simp [SymValCtx.insideLoanShr] at hns
  have hnot := ovs_plug_not_outer_of_ne_hole (v_hole := v_hole) hne hns
  induction hcomp with
  | typeVar hres hrl htrs hgp harg hres_a hsized _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    have hown_a := evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx
      hres hrl htrs hgp harg hres_a hsized γt p_root v_llbc
    icases ih hsz $$ [Hown Hfrac] with
      ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hc', hsh'⟩, #Htr, Ht', Hw, Hfrac'⟩
    · isplitl [Hown]; · { iapply hown_a.mp; iexact Hown }; iexact Hfrac
    ihave #Htr' := SymCtxPlaceTrace_congr_root_ty env L hne _ hres_a hres rfl p_root v_llbc t' p' v_sub $$ Htr
    iexists t', p', τ_sub, v_sub, repl
    isplitr; · ipureintro; exact ⟨hc', hsh'⟩
    isplitr; · iexact Htr'
    isplitl [Ht']; · iexact Ht'
    isplitl [Hw]
    · iintro %u Hu
      iapply (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx
        hres hrl htrs hgp harg hres_a hsized γt p_root (repl u)).mpr
      iapply Hw; iexact Hu
    · iexact Hfrac'
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid hfuelOwn _ _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    have hown_eq := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx
      hres hrl htrs hgp hadt hkind hct hres_mid γt p_root v_llbc
    dsimp only at hown_eq
    icases ih hsz $$ [Hown Hfrac] with
      ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hc', hsh'⟩, #Htr, Ht', Hw, Hfrac'⟩
    · isplitl [Hown]; · { iapply (hfuelOwn γt p_root v_llbc).mp; rw [← hown_eq]; iexact Hown }
      iexact Hfrac
    ihave #Htr' := SymCtxPlaceTrace_congr_root_ty env L hne _ hres_mid hres rfl p_root v_llbc t' p' v_sub $$ Htr
    iexists t', p', τ_sub, v_sub, repl
    isplitr; · ipureintro; exact ⟨hc', hsh'⟩
    isplitr; · iexact Htr'
    isplitl [Ht']; · iexact Ht'
    isplitl [Hw]
    · iintro %u Hu
      have hown_u := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx
        hres hrl htrs hgp hadt hkind hct hres_mid γt p_root (repl u)
      dsimp only at hown_u; rw [hown_u]
      iapply (hfuelOwn γt p_root (repl u)).mpr; iapply Hw; iexact Hu
    · iexact Hfrac'
  | patternPoly hres _ _ _ hres_b hty hfOwn _ _ _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    icases ih hsz $$ [Hown Hfrac] with
      ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hc', hsh'⟩, #Htr, Ht', Hw, Hfrac'⟩
    · isplitl [Hown]; · { iapply (hfOwn γt p_root v_llbc).mp; iexact Hown }; iexact Hfrac
    ihave #Htr' := SymCtxPlaceTrace_congr_root_ty env L hne _ hres_b hres hty p_root v_llbc t' p' v_sub $$ Htr
    iexists t', p', τ_sub, v_sub, repl
    isplitr; · ipureintro; exact ⟨hc', hsh'⟩
    isplitr; · iexact Htr'
    isplitl [Ht']; · iexact Ht'
    isplitl [Hw]
    · iintro %u Hu; iapply (hfOwn γt p_root (repl u)).mpr; iapply Hw; iexact Hu
    · iexact Hfrac'
  | @patternSym base pat _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    rw [symCtxTraversesSized_pattern_iff env hne] at hsz
    icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat v_llbc hnot).mp $$
      Hfrac with Hfrac_b
    icases ih hsz $$ [Hown Hfrac_b] with
      ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hc', hsh'⟩, #Htr, Ht', Hw, Hfrac_b'⟩
    · iframe Hown Hfrac_b
    iexists t', p', τ_sub, v_sub, repl
    isplitr; · ipureintro; exact ⟨hc', .pattern hne hnoLS hsh'⟩
    isplitr
    · iapply (ovs_eq_entails (SymCtxPlaceTrace_pattern env L C base pat _ p_root v_llbc t' p' v_sub).symm) $$ Htr
    isplitl [Ht']; · iexact Ht'
    isplitl [Hw]; · iexact Hw
    · iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat v_llbc hnot).mpr
      iexact Hfrac_b'
  | @structTuple τs id tyApps cArgs trArgs _ _ _ _ _ _ _ _ _ _ _ _ _
      hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hnp hlen1 hlen2 hlay hcf htupName hwf _ =>
    cases τs with
    | nil => exact False.elim (symCtxTraversesSized_leafOrOpaque_false env hne (τ := .tuple []) trivial hsz)
    | cons τ₀ τ_rest =>
      refine hbase (.tuple (τ₀ :: τ_rest)) (.poly id tyApps cArgs trArgs) trivial
        (fun _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
        (fun _ _ _ _ _ _ _ _ _ _ he h1 h2 => by
          cases he; rw [hgp] at h1; cases h1; rw [hadt] at h2; cases h2; rw [hkind]; intro hk; cases hk)
        (fun _ _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
        hsz (.structTuple hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hnp hlen1 hlen2 hlay hcf htupName hwf)
  | @structAdt id_s rs ts cs trs fTys id tyApps cArgs trArgs _ _ _ _ _ _ _ _ _ _ _ _ _
      hstruct hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hnp hlen1 hlen2 hno_enum hlay hcf
      hnotOp hdecl hmc hwf _ =>
    refine hbase (.adt id_s rs ts cs trs) (.poly id tyApps cArgs trArgs) (Or.inl (by simp [hstruct]))
      (fun _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      (fun _ _ _ _ _ _ _ _ _ _ he h1 h2 => by
        cases he; rw [hgp] at h1; cases h1; rw [hadt] at h2; cases h2; rw [hkind]; intro hk; cases hk)
      (fun _ _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      hsz (.structAdt hstruct hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hnp hlen1 hlen2
        hno_enum hlay hcf hnotOp hdecl hmc hwf)
  | @enumAdt id_s rs ts cs trs id tyApps cArgs trArgs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hres hrl htrs hgp hadt hkind hct hnone hnb hnu henum hnp hno_struct hex_v hlay_v hcompat_v
      hnotOp hdecl hmc hwf _ =>
    by_cases hsome : ∃ vid d, (enumVariantFieldSymTys? env.krate id_s vid d rs ts cs trs).isSome = true
    · refine hbase (.adt id_s rs ts cs trs) (.poly id tyApps cArgs trArgs) (Or.inr hsome)
        (fun _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
        (fun _ _ _ _ _ _ _ _ _ _ he h1 h2 => by
          cases he; rw [hgp] at h1; cases h1; rw [hadt] at h2; cases h2; rw [hkind]; intro hk; cases hk)
        (fun _ _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
        hsz (.enumAdt hres hrl htrs hgp hadt hkind hct hnone hnb hnu henum hnp hno_struct hex_v
          hlay_v hcompat_v hnotOp hdecl hmc hwf)
    · have hall_none : ∀ vid d, enumVariantFieldSymTys? env.krate id_s vid d rs ts cs trs = none := fun vid d => by
        cases he : enumVariantFieldSymTys? env.krate id_s vid d rs ts cs trs with
        | none => rfl | some _ => exact False.elim (hsome ⟨vid, d, by simp [he]⟩)
      exact False.elim (symCtxTraversesSized_leafOrOpaque_false env hne (τ := .adt id_s rs ts cs trs)
        (Or.inr ⟨hno_struct, hall_none⟩) hsz)
  | array hres hrl htrs hgp harr hlay_a hlay_e hal hfit hres_el hty_el hlen hcomp_el hwf _ =>
    refine hbase _ _ trivial
      (fun _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      (fun _ _ _ _ _ _ _ _ _ _ he h1 _ => by cases he; rw [hgp] at h1; cases h1)
      (fun _ _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      hsz (.array hres hrl htrs hgp harr hlay_a hlay_e hal hfit hres_el hty_el hlen hcomp_el hwf)
  | refMut hres hrl htrs hgp hlay hcomp_in hwf _ =>
    refine hbase _ _ trivial
      (fun _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      (fun _ _ _ _ _ _ _ _ _ _ he h1 _ => by cases he; rw [hgp] at h1; cases h1)
      (fun _ _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      hsz (.refMut hres hrl htrs hgp hlay hcomp_in hwf)
  | box hres hrl htrs hgp hlay hcomp_in hwf _ =>
    refine hbase _ _ trivial
      (fun _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      (fun _ _ _ _ _ _ _ _ _ _ he h1 _ => by cases he; rw [hgp] at h1; cases h1)
      (fun _ _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      hsz (.box hres hrl htrs hgp hlay hcomp_in hwf)
  | adtBox hres hrl htrs hgp hadt hna hct hnone hbox ht0 hlay hcomp_in hwf _ =>
    refine hbase _ _ trivial
      (fun _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      (fun _ _ _ _ _ _ _ _ _ _ he h1 h2 => by
        cases he; rw [hgp] at h1; cases h1; rw [hadt] at h2; cases h2; exact hna _)
      (fun _ _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      hsz (.adtBox hres hrl htrs hgp hadt hna hct hnone hbox ht0 hlay hcomp_in hwf)
  | hiResolved hleaf₀ heq₀ =>
    exact False.elim (symCtxTraversesSized_leafOrOpaque_false env hne (hleaf₀.of_regionShapeEq heq₀) hsz)
  | refShr | rawPtr | fnPtr | never | slice =>
    exact False.elim (symCtxTraversesSized_nonContainer_false env hne trivial hsz)
  | unsafeCell hno_s hno_e =>
    exact False.elim (symCtxTraversesSized_leafOrOpaque_false env hne
      (τ := .adt _ _ _ _ _) (Or.inr ⟨hno_s, hno_e⟩) hsz)

private def OphPlaceFocusGoal (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (C : SymValCtx) : Prop :=
  ∀ (τ : SymTy) (t_root : TyApp) (p_root : MrPlace) (F : BorShrFracMap) (v_llbc : LLBCVal),
    C.insideLoanShr = false → SymCtxTraversesSized env C τ → SymTyAppCompat env τ t_root →
    ((evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
    ∃ (t' : TyApp) (p' : MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
      ⌜SymTyAppCompat env τ_sub t' ∧ OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl⌝ ∗
      SymCtxPlaceTrace env L C τ t_root p_root v_llbc t' p' v_sub ∗
      (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub ∗
      (∀ u, (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' u -∗
        (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root (repl u)) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc)

private theorem oph_place_step_tuple (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (ih_c : OphPlaceFocusGoal env L Γ Γ_symB S γt v_hole C_i) :
    OphPlaceFocusGoal env L Γ Γ_symB S γt v_hole (.tuple pre C_i post) :=
  fun τ t_root p_root F v_llbc hns hsz hcomp => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine oph_place_focus_peel env L Γ Γ_symB S γt (by simp) hns p_root F v_hole v_llbc
      (fun τ_c t_c hbare hnoTV hnoAl hnoPat hsz_c hcomp_c => ?_) hsz hcomp
    cases hcomp_c with
    | typeVar _ _ _ hgp => exact False.elim (hnoTV _ _ _ _ _ rfl hgp)
    | adtAlias _ _ _ hgp hadt hk => exact False.elim (hnoAl _ _ _ _ _ _ _ _ _ _ rfl hgp hadt hk)
    | patternPoly _ _ _ hgp => exact False.elim (hnoPat _ _ _ _ _ _ rfl hgp)
    | patternSym => exact False.elim hbare
    | hiResolved hleaf₀ heq₀ =>
      exact False.elim (symCtxTraversesSized_leafOrOpaque_false env (by simp)
        (hleaf₀.of_regionShapeEq heq₀) hsz_c)
    | array | refMut | box | adtBox | refShr | rawPtr | fnPtr | never | slice =>
      unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c
    | unsafeCell hno_s _ =>
      unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore, hno_s] at hsz_c
    | enumAdt _ _ _ _ _ _ _ _ _ _ _ _ hno_s =>
      unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore, hno_s] at hsz_c
    | @structTuple τs id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs'
        adt fields mConsts' rTraits' sizedFields head hres hrl htrs hgp hadt hkind hct
        hnone hnotBox hnotUC htup hnp hlen1 hlen2 hlay_fields hcompat_fields =>
      iintro ⟨Hown, Hfrac⟩
      cases hv : v_llbc with
      | tuple vs =>
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F
          (pre ++ C_i.plug v_hole :: post) τs vs).mp $$ Hfrac with ⟨%⟨hτs_len, hvs_len⟩, Hlist⟩
        have hlt : pre.length < τs.length := by rw [← hτs_len]; simp
        obtain ⟨τ_mid, hτ_mid⟩ : ∃ m, τs[pre.length]? = some m :=
          ⟨τs[pre.length], List.getElem?_eq_getElem hlt⟩
        obtain ⟨τ_pre, τ_post, rfl, hτ_pre⟩ := ovs_split_list_eq hτ_mid
        have hτ_post : τ_post.length = post.length := by
          simp only [List.length_append, List.length_cons] at hτs_len; omega
        have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
        obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m :=
          ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
        obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := ovs_split_list_eq hv_mid
        have hvs_post : vs_post.length = post.length := by
          simp only [List.length_append, List.length_cons] at hvs_len; omega
        have hlen_p : (vs_pre ++ v_mid :: vs_post).length = sizedFields.length ∧
            (vs_pre ++ v_mid :: vs_post).length = fields.length :=
          ⟨hvs_len.trans (hτs_len.trans hlen1), hvs_len.trans (hτs_len.trans hlen2)⟩
        icases (evalOwnPlace_struct_aligned_of_nonPacked env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
          hnone hnotBox hnotUC htup hnp γt p_root (vs_pre ++ v_mid :: vs_post) hlen_p) $$ Hown with %hal
        have hlt_sf : pre.length < sizedFields.length := hlen1 ▸ hlt
        let off := sizedFields[pre.length].1
        let fty := sizedFields[pre.length].2
        have hsfi : sizedFields[pre.length]? = some (off, fty) := List.getElem?_eq_getElem hlt_sf
        have hlt_f : pre.length < fields.length := hlen2 ▸ hlt
        let fieldApps := fields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
        have hlt_fa : pre.length < fieldApps.length := by simp [fieldApps, hlt_f]
        let ti := fieldApps[pre.length]
        have hti : fieldApps[pre.length]? = some ti := List.getElem?_eq_getElem hlt_fa
        obtain ⟨rty_i, subSz, subAl, hr_i, hty_i, hlay_i, hfit⟩ :=
          hlay_fields pre.length ti off fty hti hsfi
        have hal_sub := oph_tupleFieldsAligned_getElem? hal hsfi hlay_i
        have hcomp_i := hcompat_fields pre.length τ_mid ti (by simp [hτ_pre]) hti
        have hsz_i : SymCtxTraversesSized env C_i τ_mid := by
          simpa [SymCtxTraversesSized, ovsStripPatternsCore, hτ_pre] using hsz_c
        have hvi : (vs_pre ++ v_mid :: vs_post)[pre.length]? = some v_mid := by simp [hvs_pre]
        icases (evalTyAppPreds_field_focus_own env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
          hnone hnotBox hnotUC htup γt p_root (vs_pre ++ v_mid :: vs_post) hlen_p hal hti hsfi hvi) $$
          Hown with ⟨Hown_mid, Hwand_outer⟩
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mp $$ Hlist with
          ⟨Hfrac_mid, Hfrac_pre, Hfrac_post⟩
        irevert Hfrac_mid; rw [Nat.zero_add]; iintro Hfrac_mid
        have ih := ih_c τ_mid ti (placeOffset p_root off) (F.atIdx pre.length) v_mid hns_i hsz_i hcomp_i
        icases ih $$ [Hown_mid Hfrac_mid] with
          ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hsh'⟩, #Htr_i, Ht', Hw_i, Hfrac_mid'⟩
        · iframe Hown_mid Hfrac_mid
        iexists t', p', τ_sub, v_sub, (fun u => .tuple (vs_pre ++ repl_i u :: vs_post))
        isplitr; · ipureintro; exact ⟨hc', .tuple hτ_pre hτ_post hvs_pre hvs_post hsh'⟩
        isplitr
        · dsimp only [SymCtxPlaceTrace]
          iexists τ_mid, ti, off, rty, rty_i, head.headSizeAndAlign.1, subSz, head.align, subAl,
            (vs_pre ++ v_mid :: vs_post), v_mid
          isplitr
          · ipureintro
            exact ⟨by simp [SymCtxStepTy?, ovsStripPatternsCore, hτ_pre],
              rfl, hvi, hres, hr_i, htup ▸ rfl, hty_i ▸ hlay_i, hfit, hal_sub⟩
          · iexact Htr_i
        isplitl [Ht']; · iexact Ht'
        isplitl [Hwand_outer Hw_i]
        · iintro %u Hu
          ihave Hu_mid := Hw_i $$ %u Hu
          ihave Hu_out := Hwand_outer $$ %(repl_i u) Hu_mid
          irevert Hu_out
          rw [show (vs_pre ++ v_mid :: vs_post).set pre.length (repl_i u) =
            vs_pre ++ repl_i u :: vs_post from by simp [hvs_pre]]
          iintro Hu_out; iexact Hu_out
        · iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F
            (pre ++ C_i.plug v_hole :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post)).mpr
          isplitr; · ipureintro; exact ⟨hτs_len, hvs_len⟩
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mpr
          rw [Nat.zero_add]; iframe Hfrac_mid' Hfrac_pre Hfrac_post
      | _ =>
        iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        iapply (ovs_ownValLoanFrac_tuple_of_not_tuple env L Γ Γ_symB S γt F _ (.tuple _) v_llbc
          (fun _ _ h => by cases h) (fun vs h => by rw [hv] at h; cases h))
        rw [hv]; iexact Hfrac
    | @structAdt id_s rs ts cs trs fTys id tyApps cArgs trArgs rty rTys rTrs declId tArgs
        cArgs' trArgs' adt fields mConsts' rTraits' sizedFields head hstruct hres hrl htrs
        hgp hadt hkind hct hnone hnotBox hnotUC htup hnp hlen1 hlen2 _ hlay_fields hcompat_fields =>
      iintro ⟨Hown, Hfrac⟩
      cases hv : v_llbc with
      | tuple vs =>
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F
          (pre ++ C_i.plug v_hole :: post) id_s rs ts cs trs vs hstruct).mp $$ Hfrac with
          ⟨%⟨hf_len, hvs_len⟩, Hlist⟩
        have hlt : pre.length < fTys.length := by rw [← hf_len]; simp
        obtain ⟨τ_mid, hτ_mid⟩ : ∃ m, fTys[pre.length]? = some m :=
          ⟨fTys[pre.length], List.getElem?_eq_getElem hlt⟩
        obtain ⟨τ_pre, τ_post, hft_eq, hτ_pre⟩ := ovs_split_list_eq hτ_mid
        have hstruct' := hstruct; rw [hft_eq] at hstruct'
        have hτ_post : τ_post.length = post.length := by
          rw [hft_eq] at hf_len; simp only [List.length_append, List.length_cons] at hf_len; omega
        have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
        obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m :=
          ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
        obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := ovs_split_list_eq hv_mid
        have hvs_post : vs_post.length = post.length := by
          simp only [List.length_append, List.length_cons] at hvs_len; omega
        have hlen_p : (vs_pre ++ v_mid :: vs_post).length = sizedFields.length ∧
            (vs_pre ++ v_mid :: vs_post).length = fields.length :=
          ⟨hvs_len.trans (hf_len.trans hlen1), hvs_len.trans (hf_len.trans hlen2)⟩
        icases (evalOwnPlace_struct_aligned_of_nonPacked env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
          hnone hnotBox hnotUC htup hnp γt p_root (vs_pre ++ v_mid :: vs_post) hlen_p) $$ Hown with %hal
        have hlt_sf : pre.length < sizedFields.length := hlen1 ▸ hlt
        let off := sizedFields[pre.length].1
        let fty := sizedFields[pre.length].2
        have hsfi : sizedFields[pre.length]? = some (off, fty) := List.getElem?_eq_getElem hlt_sf
        have hlt_f : pre.length < fields.length := hlen2 ▸ hlt
        let fieldApps := fields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
        have hlt_fa : pre.length < fieldApps.length := by simp [fieldApps, hlt_f]
        let ti := fieldApps[pre.length]
        have hti : fieldApps[pre.length]? = some ti := List.getElem?_eq_getElem hlt_fa
        obtain ⟨rty_i, subSz, subAl, hr_i, hty_i, hlay_i, hfit⟩ :=
          hlay_fields pre.length ti off fty hti hsfi
        have hal_sub := oph_tupleFieldsAligned_getElem? hal hsfi hlay_i
        have hcomp_i := hcompat_fields pre.length τ_mid ti hτ_mid hti
        have hsz_i : SymCtxTraversesSized env C_i τ_mid :=
          symCtxTraversesSized_tuple_adt_step env hsz_c hstruct hτ_mid
        have hvi : (vs_pre ++ v_mid :: vs_post)[pre.length]? = some v_mid := by simp [hvs_pre]
        icases (evalTyAppPreds_field_focus_own env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
          hnone hnotBox hnotUC htup γt p_root (vs_pre ++ v_mid :: vs_post) hlen_p hal hti hsfi hvi) $$
          Hown with ⟨Hown_mid, Hwand_outer⟩
        irevert Hlist; rw [hft_eq]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mp $$ Hlist with
          ⟨Hfrac_mid, Hfrac_pre, Hfrac_post⟩
        irevert Hfrac_mid; rw [Nat.zero_add]; iintro Hfrac_mid
        have ih := ih_c τ_mid ti (placeOffset p_root off) (F.atIdx pre.length) v_mid hns_i hsz_i hcomp_i
        icases ih $$ [Hown_mid Hfrac_mid] with
          ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hsh'⟩, #Htr_i, Ht', Hw_i, Hfrac_mid'⟩
        · iframe Hown_mid Hfrac_mid
        iexists t', p', τ_sub, v_sub, (fun u => .tuple (vs_pre ++ repl_i u :: vs_post))
        isplitr; · ipureintro; exact ⟨hc', .struct hstruct' hτ_pre hτ_post hvs_pre hvs_post hsh'⟩
        isplitr
        · dsimp only [SymCtxPlaceTrace]
          iexists τ_mid, ti, off, rty, rty_i, head.headSizeAndAlign.1, subSz, head.align, subAl,
            (vs_pre ++ v_mid :: vs_post), v_mid
          isplitr
          · ipureintro
            exact ⟨by simp [SymCtxStepTy?, ovsStripPatternsCore, hstruct, hτ_mid],
              rfl, hvi, hres, hr_i, htup ▸ rfl, hty_i ▸ hlay_i, hfit, hal_sub⟩
          · iexact Htr_i
        isplitl [Ht']; · iexact Ht'
        isplitl [Hwand_outer Hw_i]
        · iintro %u Hu
          ihave Hu_mid := Hw_i $$ %u Hu
          ihave Hu_out := Hwand_outer $$ %(repl_i u) Hu_mid
          irevert Hu_out
          rw [show (vs_pre ++ v_mid :: vs_post).set pre.length (repl_i u) =
            vs_pre ++ repl_i u :: vs_post from by simp [hvs_pre]]
          iintro Hu_out; iexact Hu_out
        · iapply (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F
            (pre ++ C_i.plug v_hole :: post) id_s rs ts cs trs (vs_pre ++ v_mid :: vs_post) hstruct').mpr
          isplitr; · ipureintro; exact ⟨by simpa [hft_eq] using hf_len, hvs_len⟩
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mpr
          rw [Nat.zero_add]; iframe Hfrac_mid' Hfrac_pre Hfrac_post
      | _ =>
        iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        iapply (ovs_ownValLoanFrac_tuple_of_not_tuple env L Γ Γ_symB S γt F _ (.adt _ _ _ _ _) v_llbc
          (fun _ _ h => by cases h) (fun vs h => by rw [hv] at h; cases h))
        rw [hv]; iexact Hfrac

private theorem oph_place_step_variant (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (tid : TypeDeclId) (vid : VariantId) (disc : Int)
    (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (ih_c : OphPlaceFocusGoal env L Γ Γ_symB S γt v_hole C_i) :
    OphPlaceFocusGoal env L Γ Γ_symB S γt v_hole (.variant tid vid disc pre C_i post) :=
  fun τ t_root p_root F v_llbc hns hsz hcomp => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine oph_place_focus_peel env L Γ Γ_symB S γt (by simp) hns p_root F v_hole v_llbc
      (fun τ_c t_c hbare hnoTV hnoAl hnoPat hsz_c hcomp_c => ?_) hsz hcomp
    cases hcomp_c with
    | typeVar _ _ _ hgp => exact False.elim (hnoTV _ _ _ _ _ rfl hgp)
    | adtAlias _ _ _ hgp hadt hk => exact False.elim (hnoAl _ _ _ _ _ _ _ _ _ _ rfl hgp hadt hk)
    | patternPoly _ _ _ hgp => exact False.elim (hnoPat _ _ _ _ _ _ rfl hgp)
    | patternSym => exact False.elim hbare
    | hiResolved hleaf₀ heq₀ =>
      exact False.elim (symCtxTraversesSized_leafOrOpaque_false env (by simp)
        (hleaf₀.of_regionShapeEq heq₀) hsz_c)
    | structTuple | array | refMut | box | adtBox | refShr | rawPtr | fnPtr | never | slice =>
      unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c
    | unsafeCell _ hno_e =>
      unfold SymCtxTraversesSized at hsz_c; dsimp only [ovsStripPatternsCore] at hsz_c
      rcases hsz_c with ⟨_, hsz_c⟩
      split at hsz_c
      · rename_i htid; rw [htid] at hsz_c; simp [hno_e] at hsz_c
      · exact False.elim hsz_c
    | structAdt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hno_e =>
      unfold SymCtxTraversesSized at hsz_c; dsimp only [ovsStripPatternsCore] at hsz_c
      rcases hsz_c with ⟨_, hsz_c⟩
      split at hsz_c
      · rename_i htid; rw [htid] at hsz_c; simp [hno_e] at hsz_c
      · exact False.elim hsz_c
    | @enumAdt id_s rs ts cs trs id tyApps cArgs trArgs rty rTys rTrs declId tArgs
        cArgs' trArgs' adt variants mConsts' rTraits' vmap dt disc_m size align
        hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum hnp _ hex_v hlay_v hcompat_v =>
      iintro ⟨Hown, Hfrac⟩
      have hid_eq : tid = id_s := by
        unfold SymCtxTraversesSized at hsz_c; dsimp only [ovsStripPatternsCore] at hsz_c
        by_cases h : tid = id_s
        · exact h
        · simp [h] at hsz_c
      subst hid_eq
      have henum_some : ∃ vTys, enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs = some vTys := by
        unfold SymCtxTraversesSized at hsz_c; dsimp only [ovsStripPatternsCore] at hsz_c
        simp only [↓reduceIte] at hsz_c
        cases he : enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
        | none => simp [he] at hsz_c
        | some vTys => exact ⟨vTys, rfl⟩
      obtain ⟨vTys, henum_ty⟩ := henum_some
      obtain ⟨vName, vFields, var, vSized, vHead, hvf, hvm, hvty, hlen1, hlen2⟩ := hex_v vid disc vTys henum_ty
      cases hv : v_llbc with
      | variant d' vs =>
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (ovs_ownValLoanFrac_variant_disc_eq env L Γ Γ_symB S γt F tid vid disc d'
          (pre ++ C_i.plug v_hole :: post) rs ts cs trs vs) $$ Hfrac with %hdisc_eq
        subst hdisc_eq
        icases (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc
          (pre ++ C_i.plug v_hole :: post) rs ts cs trs vs henum_ty).mp $$ Hfrac with
          ⟨%⟨hf_len, hvs_len⟩, Hlist⟩
        have hlt : pre.length < vTys.length := by rw [← hf_len]; simp
        obtain ⟨τ_mid, hτ_mid⟩ : ∃ m, vTys[pre.length]? = some m :=
          ⟨vTys[pre.length], List.getElem?_eq_getElem hlt⟩
        obtain ⟨τ_pre, τ_post, hvt_eq, hτ_pre⟩ := ovs_split_list_eq hτ_mid
        have henum_ty' := henum_ty; rw [hvt_eq] at henum_ty'
        have hτ_post : τ_post.length = post.length := by
          rw [hvt_eq] at hf_len; simp only [List.length_append, List.length_cons] at hf_len; omega
        have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
        obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m :=
          ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
        obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := ovs_split_list_eq hv_mid
        have hvs_post : vs_post.length = post.length := by
          simp only [List.length_append, List.length_cons] at hvs_len; omega
        have hlen_p : (vs_pre ++ v_mid :: vs_post).length = vSized.length ∧
            (vs_pre ++ v_mid :: vs_post).length = vFields.length :=
          ⟨hvs_len.trans (hf_len.trans hlen1), hvs_len.trans (hf_len.trans hlen2)⟩
        icases (evalOwnPlace_enum_splittable_of_nonPacked env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
          hnone hnotBox hnotUC henum hnp hvf hvm hvty γt p_root (vs_pre ++ v_mid :: vs_post) hlen_p) $$
          Hown with %⟨hdisj, hal⟩
        have hlt_sf : pre.length < vSized.length := hlen1 ▸ hlt
        let off := vSized[pre.length].1
        let fty := vSized[pre.length].2
        have hsfi : vSized[pre.length]? = some (off, fty) := List.getElem?_eq_getElem hlt_sf
        have hlt_f : pre.length < vFields.length := hlen2 ▸ hlt
        let vFieldApps := vFields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
        have hlt_fa : pre.length < vFieldApps.length := by simp [vFieldApps, hlt_f]
        let ti := vFieldApps[pre.length]
        have hti : vFieldApps[pre.length]? = some ti := List.getElem?_eq_getElem hlt_fa
        obtain ⟨rty_i, subSz, subAl, hr_i, hty_i, hlay_i, hfit⟩ :=
          hlay_v vid disc vTys vName vFields var vSized vHead henum_ty hvf hvm hvty
            pre.length ti off fty hti hsfi
        have hal_sub := oph_tupleFieldsAligned_getElem? hal hsfi hlay_i
        have hcomp_i := hcompat_v vid disc vTys vName vFields var vSized vHead henum_ty hvf hvm hvty
          pre.length τ_mid ti hτ_mid hti
        have hsz_i : SymCtxTraversesSized env C_i τ_mid :=
          symCtxTraversesSized_variant_adt_step env hsz_c henum_ty hτ_mid
        have hvi : (vs_pre ++ v_mid :: vs_post)[pre.length]? = some v_mid := by simp [hvs_pre]
        icases (evalTyAppPreds_enumField_focus_own env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
          hnone hnotBox hnotUC henum hvf hvm hvty γt p_root (vs_pre ++ v_mid :: vs_post)
          hlen_p hdisj hal hti hsfi hvi) $$ Hown with ⟨Hown_mid, Hwand_outer⟩
        irevert Hlist; rw [hvt_eq]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mp $$ Hlist with
          ⟨Hfrac_mid, Hfrac_pre, Hfrac_post⟩
        irevert Hfrac_mid; rw [Nat.zero_add]; iintro Hfrac_mid
        have ih := ih_c τ_mid ti (placeOffset p_root off) (F.atIdx pre.length) v_mid hns_i hsz_i hcomp_i
        icases ih $$ [Hown_mid Hfrac_mid] with
          ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hsh'⟩, #Htr_i, Ht', Hw_i, Hfrac_mid'⟩
        · iframe Hown_mid Hfrac_mid
        iexists t', p', τ_sub, v_sub, (fun u => .variant disc (vs_pre ++ repl_i u :: vs_post))
        isplitr; · ipureintro; exact ⟨hc', .variant henum_ty' hτ_pre hτ_post hvs_pre hvs_post hsh'⟩
        isplitr
        · dsimp only [SymCtxPlaceTrace]
          iexists τ_mid, ti, off, rty, rty_i, size, subSz, align, subAl,
            (vs_pre ++ v_mid :: vs_post), v_mid
          isplitr
          · ipureintro
            exact ⟨by simp [SymCtxStepTy?, ovsStripPatternsCore, henum_ty, hτ_mid],
              rfl, hvi, hres, hr_i, henum ▸ rfl, hty_i ▸ hlay_i, hfit, hal_sub⟩
          · iexact Htr_i
        isplitl [Ht']; · iexact Ht'
        isplitl [Hwand_outer Hw_i]
        · iintro %u Hu
          ihave Hu_mid := Hw_i $$ %u Hu
          ihave Hu_out := Hwand_outer $$ %(repl_i u) Hu_mid
          irevert Hu_out
          rw [show (vs_pre ++ v_mid :: vs_post).set pre.length (repl_i u) =
            vs_pre ++ repl_i u :: vs_post from by simp [hvs_pre]]
          iintro Hu_out; iexact Hu_out
        · iapply (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc
            (pre ++ C_i.plug v_hole :: post) rs ts cs trs (vs_pre ++ v_mid :: vs_post) henum_ty').mpr
          isplitr; · ipureintro; exact ⟨by simpa [hvt_eq] using hf_len, hvs_len⟩
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mpr
          rw [Nat.zero_add]; iframe Hfrac_mid' Hfrac_pre Hfrac_post
      | _ =>
        iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        iapply (ovs_ownValLoanFrac_variant_of_not_variant env L Γ Γ_symB S γt F tid vid disc _
          (.adt _ _ _ _ _) v_llbc (fun _ _ h => by cases h) (fun d vs h => by rw [hv] at h; cases h))
        rw [hv]; iexact Hfrac

private theorem oph_place_step_array (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (et : SymTy) (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (ih_c : OphPlaceFocusGoal env L Γ Γ_symB S γt v_hole C_i) :
    OphPlaceFocusGoal env L Γ Γ_symB S γt v_hole (.array et pre C_i post) :=
  fun τ t_root p_root F v_llbc hns hsz hcomp => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine oph_place_focus_peel env L Γ Γ_symB S γt (by simp) hns p_root F v_hole v_llbc
      (fun τ_c t_c hbare hnoTV hnoAl hnoPat hsz_c hcomp_c => ?_) hsz hcomp
    cases hcomp_c with
    | typeVar _ _ _ hgp => exact False.elim (hnoTV _ _ _ _ _ rfl hgp)
    | adtAlias _ _ _ hgp hadt hk => exact False.elim (hnoAl _ _ _ _ _ _ _ _ _ _ rfl hgp hadt hk)
    | patternPoly _ _ _ hgp => exact False.elim (hnoPat _ _ _ _ _ _ rfl hgp)
    | patternSym => exact False.elim hbare
    | hiResolved hleaf₀ heq₀ =>
      exact False.elim (symCtxTraversesSized_leafOrOpaque_false env (by simp)
        (hleaf₀.of_regionShapeEq heq₀) hsz_c)
    | structTuple | structAdt | enumAdt | refMut | box | adtBox
    | refShr | rawPtr | fnPtr | never | slice | unsafeCell =>
      unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c
    | @array elemTy len id tyApps cArgs trArgs rty rty_el rTys rTrs elem count mElem mCount
        arrSz elemSz elemAl hres hrl htrs hgp harr hlay_a hlay_e hal_el hfit_arr
        hres_el hty_el hlen_eq hcomp_el =>
      iintro ⟨Hown, Hfrac⟩
      cases hv : v_llbc with
      | array vs =>
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et elemTy
          (pre ++ C_i.plug v_hole :: post) len vs).mp $$ Hfrac with ⟨%⟨hlen_es, hvs_len⟩, Hlist⟩
        have hlen_p : vs.length = mCount.toNat := by rw [hvs_len, hlen_es, hlen_eq]
        have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
        obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m :=
          ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
        obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := ovs_split_list_eq hv_mid
        have hvs_post : vs_post.length = post.length := by
          simp only [List.length_append, List.length_cons] at hvs_len; omega
        have hvi : (vs_pre ++ v_mid :: vs_post)[pre.length]? = some v_mid := by simp [hvs_pre]
        icases (evalTyAppPreds_index_focus_own env.hκ.toInstCtx hres hrl htrs hgp harr hlay_e γt p_root
          (vs_pre ++ v_mid :: vs_post) hlen_p hvi) $$ Hown with ⟨Hown_mid, Hwand_outer⟩
        have hlen_rep : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by
          simp; omega
        have hlen_eq' : len = pre.length + 1 + post.length := hlen_es.symm.trans hlen_rep
        have hfit_i : (⟨pre.length * elemSz.raw⟩ : Offset).raw + elemSz.raw ≤ arrSz.raw := by
          have h1 : (pre.length + 1) * elemSz.raw ≤ len * elemSz.raw :=
            Nat.mul_le_mul_right elemSz.raw (by omega)
          have h2 : pre.length * elemSz.raw + elemSz.raw = (pre.length + 1) * elemSz.raw := by
            rw [Nat.add_mul, Nat.one_mul]
          exact Nat.le_trans (h2 ▸ h1) hfit_arr
        irevert Hlist; rw [hlen_rep, ovs_replicate_split elemTy pre.length post.length]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
          vs_pre v_mid vs_post (by simp) hvs_pre).mp $$ Hlist with ⟨Hfrac_mid, Hfrac_pre, Hfrac_post⟩
        irevert Hfrac_mid; rw [Nat.zero_add]; iintro Hfrac_mid
        have hsz_i : SymCtxTraversesSized env C_i elemTy := symCtxTraversesSized_array_step env hsz_c
        have ih := ih_c elemTy (.poly elem tyApps cArgs trArgs) (placeOffset p_root ⟨pre.length * elemSz.raw⟩)
          (F.atIdx pre.length) v_mid hns_i hsz_i hcomp_el
        icases ih $$ [Hown_mid Hfrac_mid] with
          ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hsh'⟩, #Htr_i, Ht', Hw_i, Hfrac_mid'⟩
        · iframe Hown_mid Hfrac_mid
        iexists t', p', τ_sub, v_sub, (fun u => .array (vs_pre ++ repl_i u :: vs_post))
        isplitr
        · ipureintro; refine ⟨hc', ?_⟩; rw [hlen_eq']; exact .array hvs_pre hvs_post hsh'
        isplitr
        · dsimp only [SymCtxPlaceTrace]
          iexists elemTy, (.poly elem tyApps cArgs trArgs), ⟨pre.length * elemSz.raw⟩, rty, rty_el,
            arrSz, elemSz, elemAl, elemAl, (vs_pre ++ v_mid :: vs_post), v_mid
          isplitr
          · ipureintro
            exact ⟨rfl, rfl, hvi, rfl, hres, hres_el, hlay_a, hty_el ▸ hlay_e, hfit_i,
              oph_array_elem_aligned pre.length hal_el⟩
          · iexact Htr_i
        isplitl [Ht']; · iexact Ht'
        isplitl [Hwand_outer Hw_i]
        · iintro %u Hu
          ihave Hu_mid := Hw_i $$ %u Hu
          ihave Hu_out := Hwand_outer $$ %(repl_i u) Hu_mid
          irevert Hu_out
          rw [show (vs_pre ++ v_mid :: vs_post).set pre.length (repl_i u) =
            vs_pre ++ repl_i u :: vs_post from by simp [hvs_pre]]
          iintro Hu_out; iexact Hu_out
        · iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et elemTy
            (pre ++ C_i.plug v_hole :: post) len (vs_pre ++ v_mid :: vs_post)).mpr
          isplitr; · ipureintro; exact ⟨hlen_es, hvs_len⟩
          rw [hlen_rep, ovs_replicate_split elemTy pre.length post.length]
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
            vs_pre v_mid vs_post (by simp) hvs_pre).mpr
          rw [Nat.zero_add]; iframe Hfrac_mid' Hfrac_pre Hfrac_post
      | _ =>
        iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        iapply (ovs_ownValLoanFrac_array_of_not_array env L Γ Γ_symB S γt F et _ (.array _ _) v_llbc
          (fun _ _ h => by cases h) (fun vs h => by rw [hv] at h; cases h))
        rw [hv]; iexact Hfrac

private theorem oph_place_step_box (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (C_i : SymValCtx)
    (ih_c : OphPlaceFocusGoal env L Γ Γ_symB S γt v_hole C_i) :
    OphPlaceFocusGoal env L Γ Γ_symB S γt v_hole (.box C_i) :=
  fun τ t_root p_root F v_llbc hns hsz hcomp => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine oph_place_focus_peel env L Γ Γ_symB S γt (by simp) hns p_root F v_hole v_llbc
      (fun τ_c t_c hbare hnoTV hnoAl hnoPat hsz_c hcomp_c => ?_) hsz hcomp
    cases hcomp_c with
    | typeVar _ _ _ hgp => exact False.elim (hnoTV _ _ _ _ _ rfl hgp)
    | adtAlias _ _ _ hgp hadt hk => exact False.elim (hnoAl _ _ _ _ _ _ _ _ _ _ rfl hgp hadt hk)
    | patternPoly _ _ _ hgp => exact False.elim (hnoPat _ _ _ _ _ _ rfl hgp)
    | patternSym => exact False.elim hbare
    | hiResolved hleaf₀ heq₀ =>
      exact False.elim (symCtxTraversesSized_leafOrOpaque_false env (by simp)
        (hleaf₀.of_regionShapeEq heq₀) hsz_c)
    | structTuple | structAdt | enumAdt | array | refMut
    | refShr | rawPtr | fnPtr | never | slice | unsafeCell =>
      unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c
    | @box innerTy id tyApps cArgs trArgs _ _ _ inner _ _ _ hres hrl htrs hgp _ hcomp_in =>
      obtain ⟨rty_c, hrc⟩ := hcomp_in.resolve?_ok
      iintro ⟨Hown, Hfrac⟩
      cases hv : v_llbc with
      | box p_heap inner_v =>
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).mp $$
          Hfrac with Hfrac_in
        icases (evalTyAppPreds_box_acc_own_trace env.hκ.toInstCtx hres hrl htrs hgp hrc
          γt p_root p_heap inner_v) $$ Hown with
          ⟨%bid, %subSz, %subAl, %hpure, #Hinfo, #Hlive, Hown_in, Hwand_outer⟩
        have hsz_i : SymCtxTraversesSized env C_i innerTy := by
          simpa [SymCtxTraversesSized, ovsStripPatternsCore] using hsz_c
        have ih := ih_c innerTy (.poly inner tyApps cArgs trArgs) p_heap F.atInner inner_v hns_i hsz_i hcomp_in
        icases ih $$ [Hown_in Hfrac_in] with
          ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hsh'⟩, #Htr_i, Ht', Hw_i, Hfrac_in'⟩
        · iframe Hown_in Hfrac_in
        iexists t', p', τ_sub, v_sub, (fun u => .box p_heap (repl_i u))
        isplitr; · ipureintro; exact ⟨hc', .box hsh'⟩
        isplitr
        · dsimp only [SymCtxPlaceTrace]
          iexists innerTy, (.poly inner tyApps cArgs trArgs), p_heap, inner_v, bid, rty_c, subSz, subAl
          isplitr
          · ipureintro
            exact ⟨rfl, rfl, hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2.1, hpure.2.2.2.2.1,
              hrc, hpure.2.2.2.2.2⟩
          · iframe Hinfo Hlive Htr_i
        isplitl [Ht']; · iexact Ht'
        isplitl [Hwand_outer Hw_i]
        · iintro %u Hu; iapply Hwand_outer; iapply Hw_i; iexact Hu
        · iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).mpr
          iexact Hfrac_in'
      | _ =>
        iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        iapply (ovs_ownValLoanFrac_box_of_not_box env L Γ Γ_symB S γt F _ (.box _) v_llbc
          (fun _ _ h => by cases h) (fun p v h => by rw [hv] at h; cases h))
        rw [hv]; iexact Hfrac
    | @adtBox innerTy id tyApps cArgs trArgs _ _ _ _ _ _ _ _ _ _ inner _ _
        hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0 _ hcomp_in =>
      obtain ⟨rty_c, hrc⟩ := hcomp_in.resolve?_ok
      iintro ⟨Hown, Hfrac⟩
      cases hv : v_llbc with
      | box p_heap inner_v =>
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).mp $$
          Hfrac with Hfrac_in
        icases (evalTyAppPreds_adtBox_acc_own_trace env.hκ.toInstCtx hres hrl htrs hgp hadt hnotAlias hct
          hnone hbox ht0 hrc γt p_root p_heap inner_v) $$ Hown with
          ⟨%bid, %subSz, %subAl, %hpure, #Hinfo, #Hlive, Hown_in, Hwand_outer⟩
        have hsz_i : SymCtxTraversesSized env C_i innerTy := by
          simpa [SymCtxTraversesSized, ovsStripPatternsCore] using hsz_c
        have ih := ih_c innerTy (.poly inner tyApps cArgs trArgs) p_heap F.atInner inner_v hns_i hsz_i hcomp_in
        icases ih $$ [Hown_in Hfrac_in] with
          ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hsh'⟩, #Htr_i, Ht', Hw_i, Hfrac_in'⟩
        · iframe Hown_in Hfrac_in
        iexists t', p', τ_sub, v_sub, (fun u => .box p_heap (repl_i u))
        isplitr; · ipureintro; exact ⟨hc', .box hsh'⟩
        isplitr
        · dsimp only [SymCtxPlaceTrace]
          iexists innerTy, (.poly inner tyApps cArgs trArgs), p_heap, inner_v, bid, rty_c, subSz, subAl
          isplitr
          · ipureintro
            exact ⟨rfl, rfl, hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2.1, hpure.2.2.2.2.1,
              hrc, hpure.2.2.2.2.2⟩
          · iframe Hinfo Hlive Htr_i
        isplitl [Ht']; · iexact Ht'
        isplitl [Hwand_outer Hw_i]
        · iintro %u Hu; iapply Hwand_outer; iapply Hw_i; iexact Hu
        · iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).mpr
          iexact Hfrac_in'
      | _ =>
        iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        iapply (ovs_ownValLoanFrac_box_of_not_box env L Γ Γ_symB S γt F _ (.box _) v_llbc
          (fun _ _ h => by cases h) (fun p v h => by rw [hv] at h; cases h))
        rw [hv]; iexact Hfrac

private theorem oph_place_step_borrowMut (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (ℓ : LLBC.Loan) (C_i : SymValCtx)
    (ih_c : OphPlaceFocusGoal env L Γ Γ_symB S γt v_hole C_i) :
    OphPlaceFocusGoal env L Γ Γ_symB S γt v_hole (.borrowMut ℓ C_i) :=
  fun τ t_root p_root F v_llbc hns hsz hcomp => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine oph_place_focus_peel env L Γ Γ_symB S γt (by simp) hns p_root F v_hole v_llbc
      (fun τ_c t_c hbare hnoTV hnoAl hnoPat hsz_c hcomp_c => ?_) hsz hcomp
    cases hcomp_c with
    | typeVar _ _ _ hgp => exact False.elim (hnoTV _ _ _ _ _ rfl hgp)
    | adtAlias _ _ _ hgp hadt hk => exact False.elim (hnoAl _ _ _ _ _ _ _ _ _ _ rfl hgp hadt hk)
    | patternPoly _ _ _ hgp => exact False.elim (hnoPat _ _ _ _ _ _ rfl hgp)
    | patternSym => exact False.elim hbare
    | hiResolved hleaf₀ heq₀ =>
      exact False.elim (symCtxTraversesSized_leafOrOpaque_false env (by simp)
        (hleaf₀.of_regionShapeEq heq₀) hsz_c)
    | structTuple | structAdt | enumAdt | array | box | adtBox
    | refShr | rawPtr | fnPtr | never | slice | unsafeCell =>
      unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c
    | @refMut ρ innerTy id tyApps cArgs trArgs _ _ _ inner _ _ hres hrl htrs hgp _ hcomp_in =>
      obtain ⟨rty_c, hrc⟩ := hcomp_in.resolve?_ok
      iintro ⟨Hown, Hfrac⟩
      have hsz_pair : isUnsizedTarget env innerTy = false ∧ SymCtxTraversesSized env C_i innerTy := by
        unfold SymCtxTraversesSized at hsz_c; simp only [ovsStripPatternsCore] at hsz_c; exact hsz_c
      irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      icases (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ
          (C_i.plug v_hole) ρ innerTy v_llbc hsz_pair.1).mp $$ Hfrac with
        ⟨%v_in, %hv_eq, Hfrac_in⟩
      subst hv_eq
      icases (evalTyAppPreds_borrowMut_acc_own env.hκ.toInstCtx hres hrl htrs hgp γt p_root (L ℓ) v_in) $$
        Hown with ⟨%p_mid, #Haddr, Hown_in, Hwand_outer⟩
      have ih := ih_c innerTy (.poly inner tyApps cArgs trArgs) p_mid F.atInner v_in
        hns_i hsz_pair.2 hcomp_in
      icases ih $$ [Hown_in Hfrac_in] with
        ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hsh'⟩, #Htr_i, Ht', Hw_i, Hfrac_in'⟩
      · iframe Hown_in Hfrac_in
      iexists t', p', τ_sub, v_sub, (fun u => .borrowMut (L ℓ) (repl_i u))
      isplitr; · ipureintro; exact ⟨hc', .borrowMut hsz_pair.1 hsh'⟩
      isplitr
      · dsimp only [SymCtxPlaceTrace]
        iexists innerTy, (.poly inner tyApps cArgs trArgs), p_mid, v_in, rty_c
        isplitr; · { ipureintro; exact ⟨rfl, hcomp_in, rfl, hrc⟩ }
        iframe Haddr Htr_i
      isplitl [Ht']; · iexact Ht'
      isplitl [Hwand_outer Hw_i]
      · iintro %u Hu; iapply Hwand_outer; iapply Hw_i; iexact Hu
      · iapply (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ
          (C_i.plug v_hole) ρ innerTy (.borrowMut (L ℓ) v_in) hsz_pair.1).mpr
        iexists v_in; isplitr; · { ipureintro; rfl }; iexact Hfrac_in'

private theorem ovs_ownValPlace_focus_and_shape (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (C : SymValCtx) (τ : SymTy) (t_root : TyApp) (p_root : MrPlace)
    (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal)
    (hns : C.insideLoanShr = false) (hsz : SymCtxTraversesSized env C τ)
    (hcomp : SymTyAppCompat env τ t_root) :
    (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
    ∃ (t' : TyApp) (p' : MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
      ⌜SymTyAppCompat env τ_sub t' ∧ OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl⌝ ∗
      SymCtxPlaceTrace env L C τ t_root p_root v_llbc t' p' v_sub ∗
      (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub ∗
      (∀ u, (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' u -∗
        (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root (repl u)) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc := by
  suffices h : OphPlaceFocusGoal env L Γ Γ_symB S γt v_hole C from
    h τ t_root p_root F v_llbc hns hsz hcomp
  clear hns hsz hcomp τ t_root p_root F v_llbc
  induction C with
  | hole =>
    intro τ t_root p_root _ v_llbc _ _ hcomp
    iintro ⟨Hown, Hfrac⟩; iexists t_root, p_root, τ, v_llbc, id
    isplitr; · ipureintro; exact ⟨hcomp, .hole τ v_llbc⟩
    isplitr; · { unfold SymCtxPlaceTrace; ipureintro; exact ⟨rfl, rfl, rfl⟩ }
    isplitl [Hown]; · iexact Hown
    isplitl []; · { iintro %u Hu; dsimp only [id]; iexact Hu }; iexact Hfrac
  | loanShr _ _ _ => intro _ _ _ _ _ hns' _ _; simp [SymValCtx.insideLoanShr] at hns'
  | slice _ _ _ _ _ => intro _ _ _ _ _ _ hsz' _; exact False.elim (symCtxTraversesSized_slice_false env hsz')
  | tuple pre C_i post ih_c => exact oph_place_step_tuple env L Γ Γ_symB S γt v_hole pre C_i post ih_c
  | variant tid vid disc pre C_i post ih_c =>
    exact oph_place_step_variant env L Γ Γ_symB S γt v_hole tid vid disc pre C_i post ih_c
  | array et pre C_i post ih_c => exact oph_place_step_array env L Γ Γ_symB S γt v_hole et pre C_i post ih_c
  | box C_i ih_c => exact oph_place_step_box env L Γ Γ_symB S γt v_hole C_i ih_c
  | borrowMut ℓ C_i ih_c => exact oph_place_step_borrowMut env L Γ Γ_symB S γt v_hole ℓ C_i ih_c

/-- `[P1-1]`, `[P1-2]` Primary placed 1-hole focusing theorem (`localHole x C`, arbitrary `C`
    with `C.insideLoanShr = false` and `SymCtxTraversesSized`):
    - Uses constrained `SymTyAppCompat env τ t_root`.
    - Exposes exact `(repl : LLBCVal → LLBCVal)`, `OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl`,
      and persistent `SymCtxPlaceTrace env L C t_root p_root v_llbc t' p' v_sub`.
    - Closing wand produces exact `(repl v_sub')` (preserving `BoxDerefPtrCoherence` across writes). -/
theorem OwnLocalHole_focus_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C : SymValCtx} {τ : SymTy} {t_root : TyApp} {p_root : MrPlace}
    {F : BorShrFracMap} {v_sym v_hole : SymVal} {v_llbc : LLBCVal}
    (hns : C.insideLoanShr = false) (hsz : SymCtxTraversesSized env C τ)
    (hcomp : SymTyAppCompat env τ t_root) (hplug : v_sym = C.plug v_hole) :
    (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      ∃ (t' : TyApp) (p' : MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜SymTyAppCompat env τ_sub t' ∧ OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl⌝ ∗
        SymCtxPlaceTrace env L C τ t_root p_root v_llbc t' p' v_sub ∗
        (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root (repl v_sub') ∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ (repl v_sub')) := by
  subst hplug; iintro H
  icases (ovs_ownValPlace_focus_and_shape env L Γ Γ_symB S γt C τ t_root p_root F v_hole v_llbc
    hns hsz hcomp) $$ H with ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hc', hsh'⟩, #Htr, Ht', Hwand_pl, Hfrac⟩
  icases (OwnValLoanFrac_focus_ctx hsh' Γ Γ_symB γt F v_hole) $$ Hfrac with ⟨Hfrac_sub, Hwand_fr⟩
  iexists t', p', τ_sub, v_sub, repl
  isplitr; · { ipureintro; exact ⟨hc', hsh'⟩ }; isplitr; · { iexact Htr }
  isplitl [Ht']; · { iexact Ht' }; isplitl [Hfrac_sub]; · iexact Hfrac_sub
  iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hu_pl Hu_fr
  isplitl [Hwand_pl Hu_pl]; · { iapply Hwand_pl; iexact Hu_pl }
  · iapply Hwand_fr; · { ipureintro; exact hctx }; · iexact Hu_fr

/-- Existential-output convenience corollary of `OwnLocalHole_focus_acc`. -/
theorem OwnLocalHole_focus_acc_any (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C : SymValCtx} {τ : SymTy} {t_root : TyApp} {p_root : MrPlace}
    {F : BorShrFracMap} {v_sym v_hole : SymVal} {v_llbc : LLBCVal}
    (hns : C.insideLoanShr = false) (hsz : SymCtxTraversesSized env C τ)
    (hcomp : SymTyAppCompat env τ t_root) (hplug : v_sym = C.plug v_hole) :
    (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      ∃ (t' : TyApp) (p' : MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal),
        ⌜SymTyAppCompat env τ_sub t'⌝ ∗
        SymCtxPlaceTrace env L C τ t_root p_root v_llbc t' p' v_sub ∗
        (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          ∃ v_llbc' : LLBCVal,
            (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root v_llbc' ∗
            OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ v_llbc') := by
  refine (OwnLocalHole_focus_acc env L Γ Γ_symB S γt hns hsz hcomp hplug).trans ?_
  iintro ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hc', _⟩, #Htr, Ht', Hfr, Hw⟩
  iexists t', p', τ_sub, v_sub; isplitr; · { ipureintro; exact hc' }; isplitr; · { iexact Htr }
  isplitl [Ht']; · { iexact Ht' }; isplitl [Hfr]; · iexact Hfr
  iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hu_pl Hu_fr
  iexists (repl v_sub'); iapply Hw $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hu_pl Hu_fr

end PlacedHoleFocusing

/-! ## Section 3: Unaddressed (`ownNoAddr`) 1-Hole Focusing & `borrowMut` Extraction -/

section UnaddressedHoleFocusing

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}

private theorem evalOwnNoAddrList_cons (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (t : TyApp) (ts : List TyApp) (γt : LLBCThreadId) (v : LLBCVal) (vs : List LLBCVal) (af : Nat) :
    evalOwnNoAddrList κ Φ (t :: ts) γt (v :: vs) af =
      iprop(evalOwnNoAddr κ Φ t γt v af ∗ evalOwnNoAddrList κ Φ ts γt vs af) := by
  rw [evalOwnNoAddrList.eq_2]

private theorem evalOwnNoAddrList_focus (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) :
    ∀ {ts_pre : List TyApp} {ti : TyApp} {ts_post : List TyApp}
      {vs_pre : List LLBCVal} {vi : LLBCVal} {vs_post : List LLBCVal},
      ts_pre.length = vs_pre.length →
      evalOwnNoAddrList κ (evalTyAppPreds κ) (ts_pre ++ ti :: ts_post) γt
        (vs_pre ++ vi :: vs_post) 64 ⊢@{IProp GF}
        (evalTyAppPreds κ ti).ownNoAddr γt vi ∗
        (∀ u, (evalTyAppPreds κ ti).ownNoAddr γt u -∗
          evalOwnNoAddrList κ (evalTyAppPreds κ) (ts_pre ++ ti :: ts_post) γt
            (vs_pre ++ u :: vs_post) 64)
  | [], ti, ts_post, [], vi, vs_post, _ => by
    simp only [List.nil_append]
    rw [evalOwnNoAddrList_cons, evalTyAppPreds_ownNoAddr]
    iintro ⟨Hi, Htail⟩
    isplitl [Hi]; · iexact Hi
    · iintro %u Hu; rw [evalOwnNoAddrList_cons, evalTyAppPreds_ownNoAddr]; iframe Hu Htail
  | _ :: _, _, _, [], _, _, hlen => by simp at hlen
  | [], _, _, _ :: _, _, _, hlen => by simp at hlen
  | t :: ts_pre, ti, ts_post, v :: vs_pre, vi, vs_post, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.cons_append]
    rw [evalOwnNoAddrList_cons]
    iintro ⟨Hhead, Htail⟩
    icases evalOwnNoAddrList_focus κ γt hlen $$ Htail with ⟨Hi, Hwand⟩
    isplitl [Hi]; · iexact Hi
    · iintro %u Hu
      rw [evalOwnNoAddrList_cons]
      isplitl [Hhead]; · iexact Hhead
      · iapply Hwand; iexact Hu

private theorem ovs_ownValCtxShape_repl_ne_outer {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal}
    {repl : LLBCVal → LLBCVal}
    (hne : C ≠ .hole) (hns : C.insideLoanShr = false)
    (hsh : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl) :
    ∀ u, repl u ≠ .bot ∧ (∀ ℓ, repl u ≠ .loanMut ℓ) ∧ (∀ ℓ s, repl u ≠ .loanShr ℓ s) := by
  induction hsh with
  | hole => exact absurd rfl hne
  | loanShrUnpinned => simp [SymValCtx.insideLoanShr] at hns
  | pattern hne' _ _ ih => exact ih hne' hns
  | tuple | struct | variant | array | slice | box | borrowMut =>
    intro u; exact ⟨(by intro h; cases h), (fun _ h => by cases h), (fun _ _ h => by cases h)⟩

private theorem ovs_ownValLoanFrac_ne_outer_nonPat
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) {C : SymValCtx} {v_hole : SymVal}
    (hne : C ≠ .hole) (hns : C.insideLoanShr = false)
    (v_llbc : LLBCVal)
    (hbad : v_llbc = .bot ∨ (∃ ℓ, v_llbc = .loanMut ℓ) ∨ (∃ ℓ s, v_llbc = .loanShr ℓ s))
    (τ : SymTy) (hno_pat : ∀ base pat, τ ≠ .pattern base pat) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF} ⌜False⌝ := by
  have hbad_tup : ∀ vs, v_llbc ≠ .tuple vs := fun vs hv => by
    rcases hbad with rfl | ⟨ℓ, rfl⟩ | ⟨ℓ, s, rfl⟩ <;> cases hv
  have hbad_var : ∀ d vs, v_llbc ≠ .variant d vs := fun d vs hv => by
    rcases hbad with rfl | ⟨ℓ, rfl⟩ | ⟨ℓ, s, rfl⟩ <;> cases hv
  have hbad_arr : ∀ vs, v_llbc ≠ .array vs := fun vs hv => by
    rcases hbad with rfl | ⟨ℓ, rfl⟩ | ⟨ℓ, s, rfl⟩ <;> cases hv
  have hbad_box : ∀ p v, v_llbc ≠ .box p v := fun p v hv => by
    rcases hbad with rfl | ⟨ℓ, rfl⟩ | ⟨ℓ, s, rfl⟩ <;> cases hv
  cases C with
  | hole => exact absurd rfl hne
  | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
  | tuple pre C_i post =>
    iintro Hfrac; iexfalso
    irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
    iapply (ovs_ownValLoanFrac_tuple_of_not_tuple env L Γ Γ_symB S γt F _ τ v_llbc hno_pat hbad_tup)
    iexact Hfrac
  | variant tid vid disc pre C_i post =>
    iintro Hfrac; iexfalso
    irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
    iapply (ovs_ownValLoanFrac_variant_of_not_variant env L Γ Γ_symB S γt F tid vid disc _ τ v_llbc
      hno_pat hbad_var)
    iexact Hfrac
  | array et pre C_i post =>
    iintro Hfrac; iexfalso
    irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
    iapply (ovs_ownValLoanFrac_array_of_not_array env L Γ Γ_symB S γt F et _ τ v_llbc
      hno_pat hbad_arr)
    iexact Hfrac
  | box C_i =>
    iintro Hfrac; iexfalso
    irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
    iapply (ovs_ownValLoanFrac_box_of_not_box env L Γ Γ_symB S γt F _ τ v_llbc hno_pat hbad_box)
    iexact Hfrac
  | slice et pre C_i post =>
    cases τ with
    | pattern base pat => exact absurd rfl (hno_pat base pat)
    | _ =>
      iintro Hfrac; iexfalso
      irevert Hfrac; dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
      dsimp only
      rcases hbad with rfl | ⟨ℓ, rfl⟩ | ⟨ℓ, s, rfl⟩ <;> (iintro %hf; ipureintro; exact hf)
  | borrowMut ℓ C_i =>
    cases τ with
    | pattern base pat => exact absurd rfl (hno_pat base pat)
    | ref _ _ rk =>
      cases rk with
      | Shared =>
        iintro Hfrac; iexfalso
        irevert Hfrac; dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
        dsimp only; iintro %hf; ipureintro; exact hf
      | Mut =>
        iintro Hfrac; iexfalso
        irevert Hfrac; dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
        dsimp only
        split
        · cases _ : env.resolveSem? _ with
          | none => iintro %hf; ipureintro; exact hf
          | some _ =>
            iintro ⟨%ℓ_w, %p', %v_in, %h_eq, _⟩; ipureintro
            rcases hbad with rfl | ⟨ℓ', rfl⟩ | ⟨ℓ', s, rfl⟩ <;> cases h_eq
        · rcases hbad with rfl | ⟨ℓ', rfl⟩ | ⟨ℓ', s, rfl⟩ <;>
            (iintro %hf; ipureintro; exact hf)
    | _ =>
      iintro Hfrac; iexfalso
      irevert Hfrac; dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
      dsimp only; iintro %hf; ipureintro; exact hf

private theorem ovs_ownValLoanFrac_ne_outer_core
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) {C : SymValCtx} {v_hole : SymVal}
    (hne : C ≠ .hole) (hns : C.insideLoanShr = false)
    (v_llbc : LLBCVal)
    (hbad : v_llbc = .bot ∨ (∃ ℓ, v_llbc = .loanMut ℓ) ∨ (∃ ℓ s, v_llbc = .loanShr ℓ s)) :
    ∀ (τ : SymTy), OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF} ⌜False⌝
  | .pattern base pat => by
    have hnot := ovs_plug_not_outer_of_ne_hole (v_hole := v_hole) hne hns
    iintro Hfrac
    icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat v_llbc hnot).mp $$
      Hfrac with Hbase
    iapply (ovs_ownValLoanFrac_ne_outer_core env L Γ Γ_symB S γt F hne hns v_llbc hbad base)
    iexact Hbase
  | .scalar _ | .tuple _ | .adt _ _ _ _ _ | .array _ _ | .slice _ | .ref _ _ _
  | .rawPtr _ _ | .box _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never =>
    ovs_ownValLoanFrac_ne_outer_nonPat env L Γ Γ_symB S γt F hne hns v_llbc hbad _ (fun _ _ h => by cases h)

private theorem evalTyAppPreds_poly_ownNoAddr_struct (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sizedFields : List (Offset × _root_.MiniRust.Ty)} {head : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (htup : rty.ty = .Tuple sizedFields head none)
    (γt : LLBCThreadId) (vs : List LLBCVal) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    let fieldApps := fields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.tuple vs) =
      iprop(⌜vs.length = fields.length⌝ ∗
        evalOwnNoAddrList κ (evalTyAppPreds κ) fieldApps γt vs 64) := by
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC,
    htup, Bool.false_eq_true, ↓reduceIte]

private theorem evalTyAppPreds_poly_ownNoAddr_enum (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator}
    {size : Size} {align : Align}
    {d : Int} {vName : String} {vFields : List PolyTyId} {var : Variant}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Enum variants)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (henum : rty.ty = .Enum vmap dt disc size align)
    (hvf : variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields))
    (hvm : vmap.get d = some var)
    (γt : LLBCThreadId) (vs : List LLBCVal) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    let vFieldApps := vFields.map (fun fid => .poly fid subApps mConsts' subTrArgs)
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.variant d vs) =
      iprop(⌜vs.length = vFields.length⌝ ∗
        evalOwnNoAddrList κ (evalTyAppPreds κ) vFieldApps γt vs 64) := by
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC,
    henum, hvf, hvm, Bool.false_eq_true, ↓reduceIte]

private theorem evalTyAppPreds_poly_ownNoAddr_array (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {elem : PolyTyId} {count : PolyConst} {mElem : _root_.MiniRust.Ty} {mCount : Int}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (harr : rty.ty = .Array mElem mCount)
    (γt : LLBCThreadId) (vs : List LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.array vs) =
      iprop(⌜vs.length = mCount.toNat⌝ ∗
        evalOwnNoAddrList κ (evalTyAppPreds κ)
          (List.replicate vs.length (.poly elem tyApps cArgs trArgs)) γt vs 64) := by
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, harr]

private theorem evalTyAppPreds_borrowMut_acc_ownNoAddr (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (ℓ : LLBC.Loan) (v_in : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.borrowMut ℓ v_in) ⊢@{IProp GF}
      ∃ p' : MrPlace, (ℓ ↦addr p') ∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' v_in ∗
        (∀ u, (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' u -∗
          (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.borrowMut ℓ u)) := by
  rw [evalTyAppPreds_poly_ownNoAddr_refMut κ hres hrl htrs hgp γt ℓ v_in]
  iintro ⟨%p', #Hp', Hin⟩
  iexists p'
  isplitr; · iexact Hp'
  isplitl [Hin]; · iexact Hin
  · iintro %u Hu
    rw [evalTyAppPreds_poly_ownNoAddr_refMut κ hres hrl htrs hgp γt ℓ u]
    iexists p'; iframe Hp' Hu

private theorem ovs_ownValLoanFrac_ne_outer_peek
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) {C : SymValCtx} {v_hole : SymVal}
    (hne : C ≠ .hole) (hns : C.insideLoanShr = false)
    (τ : SymTy) (F : BorShrFracMap) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
      ⌜v_llbc ≠ .bot ∧ (∀ ℓ, v_llbc ≠ .loanMut ℓ) ∧ (∀ ℓ s, v_llbc ≠ .loanShr ℓ s)⌝ ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc := by
  by_cases h1 : v_llbc = .bot
  · iintro Hfrac; iexfalso
    iapply ovs_ownValLoanFrac_ne_outer_core env L Γ Γ_symB S γt F hne hns v_llbc (.inl h1) τ
    iexact Hfrac
  · by_cases h2 : ∃ ℓ, v_llbc = .loanMut ℓ
    · iintro Hfrac; iexfalso
      iapply ovs_ownValLoanFrac_ne_outer_core env L Γ Γ_symB S γt F hne hns v_llbc (.inr (.inl h2)) τ
      iexact Hfrac
    · by_cases h3 : ∃ ℓ s, v_llbc = .loanShr ℓ s
      · iintro Hfrac; iexfalso
        iapply ovs_ownValLoanFrac_ne_outer_core env L Γ Γ_symB S γt F hne hns v_llbc (.inr (.inr h3)) τ
        iexact Hfrac
      · iintro Hfrac
        isplitr
        · ipureintro; exact ⟨h1, fun ℓ hv => h2 ⟨ℓ, hv⟩, fun ℓ s hv => h3 ⟨ℓ, s, hv⟩⟩
        · iexact Hfrac

/-- Wrapper-peeling & leaf-elimination combinator for unaddressed 1-hole focusing (`C ≠ .hole`). -/
private theorem oph_noAddr_focus_peel (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C : SymValCtx} (hne : C ≠ .hole) (hns : C.insideLoanShr = false)
    (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal)
    (hbase : ∀ (τ_c : SymTy) (t_c : TyApp),
      SymTyIsBareContainer env.krate τ_c →
      (∀ id vid tyApps cArgs trArgs, t_c = .poly id tyApps cArgs trArgs →
        getPolyTy? pc.bundle id ≠ .ok (.TypeVar 0 vid)) →
      (∀ id tyApps cArgs trArgs declId tArgs cArgs' trArgs' adt inner,
        t_c = .poly id tyApps cArgs trArgs →
        getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
        findAdt? pc.bundle declId = .ok adt → adt.kind ≠ .Alias inner) →
      (∀ id tyApps cArgs trArgs base pat?,
        t_c = .poly id tyApps cArgs trArgs →
        getPolyTy? pc.bundle id ≠ .ok (.Pattern base pat?)) →
      SymCtxTraversesSized env C τ_c →
      SymTyAppCompat env τ_c t_c →
      (evalTyAppPreds env.hκ.toInstCtx t_c).ownNoAddr γt v_llbc ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ_c v_llbc ⊢@{IProp GF}
      ∃ (t' : TyApp) (p? : Option MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal)
        (repl : LLBCVal → LLBCVal),
        ⌜SymTyAppCompat env τ_sub t' ∧
          OwnValCtxShape env L S C τ_c v_llbc τ_sub v_sub repl⌝ ∗
        SymCtxOptPlaceTrace env L C τ_c t_c v_llbc t' p? v_sub ∗
        OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? v_sub ∗
        (∀ u, OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? u -∗
          (evalTyAppPreds env.hκ.toInstCtx t_c).ownNoAddr γt (repl u)) ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ_c v_llbc)
    {τ : SymTy} {t_root : TyApp}
    (hsz : SymCtxTraversesSized env C τ)
    (hcomp : SymTyAppCompat env τ t_root) :
    (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
    ∃ (t' : TyApp) (p? : Option MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal)
      (repl : LLBCVal → LLBCVal),
      ⌜SymTyAppCompat env τ_sub t' ∧
        OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl⌝ ∗
      SymCtxOptPlaceTrace env L C τ t_root v_llbc t' p? v_sub ∗
      OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? v_sub ∗
      (∀ u, OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? u -∗
        (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt (repl u)) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc := by
  have hnoLS : ∀ ℓ C', C ≠ .loanShr ℓ C' := fun ℓ C' h => by
    subst h; simp [SymValCtx.insideLoanShr] at hns
  have hnot := ovs_plug_not_outer_of_ne_hole (v_hole := v_hole) hne hns
  induction hcomp with
  | typeVar hres hrl htrs hgp harg _ _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    icases (ovs_ownValLoanFrac_ne_outer_peek env L Γ Γ_symB S γt hne hns _ F v_llbc) $$ Hfrac with
      ⟨%⟨hne_v, hno_v⟩, Hfrac⟩
    irevert Hown
    rw [evalTyAppPreds_poly_ownNoAddr_typeVar_core env.hκ.toInstCtx hres hrl htrs hgp harg γt hne_v hno_v]
    iintro Hown
    icases ih hsz $$ [Hown Hfrac] with
      ⟨%t', %p?, %τ_sub, %v_sub, %repl, %⟨hc', hsh'⟩, #Htr, Ht', Hw, Hfrac'⟩
    · iframe Hown Hfrac
    iexists t', p?, τ_sub, v_sub, repl
    isplitr; · ipureintro; exact ⟨hc', hsh'⟩
    isplitr
    · iapply (ovs_eq_entails (SymCtxOptPlaceTrace_congr_root env L hne _ _ _ v_llbc t' p? v_sub).symm) $$ Htr
    isplitl [Ht']; · iexact Ht'
    isplitl [Hw]
    · iintro %u Hu
      have hrepl := ovs_ownValCtxShape_repl_ne_outer hne hns hsh' u
      iapply (ovs_eq_entails (evalTyAppPreds_poly_ownNoAddr_typeVar_core env.hκ.toInstCtx hres hrl htrs hgp harg γt
        hrepl.1 hrepl.2).symm)
      iapply Hw; iexact Hu
    · iexact Hfrac'
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid _ hfuelNA _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    icases (ovs_ownValLoanFrac_ne_outer_peek env L Γ Γ_symB S γt hne hns _ F v_llbc) $$ Hfrac with
      ⟨%⟨hne_v, hno_v⟩, Hfrac⟩
    have hown_eq := evalTyAppPreds_poly_ownNoAddr_adtAlias_core env.hκ.toInstCtx
      hres hrl htrs hgp hadt hkind hct hres_mid γt hne_v hno_v
    dsimp only at hown_eq
    icases ih hsz $$ [Hown Hfrac] with
      ⟨%t', %p?, %τ_sub, %v_sub, %repl, %⟨hc', hsh'⟩, #Htr, Ht', Hw, Hfrac'⟩
    · isplitl [Hown]; · { iapply (hfuelNA γt v_llbc).mp; rw [← hown_eq]; iexact Hown }
      iexact Hfrac
    iexists t', p?, τ_sub, v_sub, repl
    isplitr; · ipureintro; exact ⟨hc', hsh'⟩
    isplitr
    · iapply (ovs_eq_entails (SymCtxOptPlaceTrace_congr_root env L hne _ _ _ v_llbc t' p? v_sub).symm) $$ Htr
    isplitl [Ht']; · iexact Ht'
    isplitl [Hw]
    · iintro %u Hu
      have hrepl := ovs_ownValCtxShape_repl_ne_outer hne hns hsh' u
      have hown_u := evalTyAppPreds_poly_ownNoAddr_adtAlias_core env.hκ.toInstCtx
        hres hrl htrs hgp hadt hkind hct hres_mid γt hrepl.1 hrepl.2
      dsimp only at hown_u
      iapply (ovs_eq_entails hown_u.symm)
      iapply (hfuelNA γt (repl u)).mpr; iapply Hw; iexact Hu
    · iexact Hfrac'
  | patternPoly _ _ _ _ _ _ _ hfNA _ _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    icases ih hsz $$ [Hown Hfrac] with
      ⟨%t', %p?, %τ_sub, %v_sub, %repl, %⟨hc', hsh'⟩, #Htr, Ht', Hw, Hfrac'⟩
    · isplitl [Hown]; · { iapply (hfNA γt v_llbc).mp; iexact Hown }; iexact Hfrac
    iexists t', p?, τ_sub, v_sub, repl
    isplitr; · ipureintro; exact ⟨hc', hsh'⟩
    isplitr
    · iapply (ovs_eq_entails (SymCtxOptPlaceTrace_congr_root env L hne _ _ _ v_llbc t' p? v_sub).symm) $$ Htr
    isplitl [Ht']; · iexact Ht'
    isplitl [Hw]
    · iintro %u Hu; iapply (hfNA γt (repl u)).mpr; iapply Hw; iexact Hu
    · iexact Hfrac'
  | @patternSym base pat _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    rw [symCtxTraversesSized_pattern_iff env hne] at hsz
    icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat v_llbc hnot).mp $$
      Hfrac with Hfrac_b
    icases ih hsz $$ [Hown Hfrac_b] with
      ⟨%t', %p?, %τ_sub, %v_sub, %repl, %⟨hc', hsh'⟩, #Htr, Ht', Hw, Hfrac_b'⟩
    · iframe Hown Hfrac_b
    iexists t', p?, τ_sub, v_sub, repl
    isplitr; · ipureintro; exact ⟨hc', .pattern hne hnoLS hsh'⟩
    isplitr
    · iapply (ovs_eq_entails (SymCtxOptPlaceTrace_pattern env L C base pat _ v_llbc t' p? v_sub).symm) $$ Htr
    isplitl [Ht']; · iexact Ht'
    isplitl [Hw]; · iexact Hw
    · iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat v_llbc hnot).mpr
      iexact Hfrac_b'
  | @structTuple τs id tyApps cArgs trArgs _ _ _ _ _ _ _ _ _ _ _ _ _
      hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hnp hlen1 hlen2 hlay hcf htupName hwf _ =>
    cases τs with
    | nil => exact False.elim (symCtxTraversesSized_leafOrOpaque_false env hne (τ := .tuple []) trivial hsz)
    | cons τ₀ τ_rest =>
      refine hbase (.tuple (τ₀ :: τ_rest)) (.poly id tyApps cArgs trArgs) trivial
        (fun _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
        (fun _ _ _ _ _ _ _ _ _ _ he h1 h2 => by
          cases he; rw [hgp] at h1; cases h1; rw [hadt] at h2; cases h2; rw [hkind]; intro hk; cases hk)
        (fun _ _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
        hsz (.structTuple hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hnp hlen1 hlen2 hlay hcf htupName hwf)
  | @structAdt id_s rs ts cs trs _ id tyApps cArgs trArgs _ _ _ _ _ _ _ _ _ _ _ _ _
      hstruct hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hnp hlen1 hlen2 hno_enum hlay hcf
      hnotOp hdecl hmc hwf _ =>
    refine hbase (.adt id_s rs ts cs trs) (.poly id tyApps cArgs trArgs) (Or.inl (by simp [hstruct]))
      (fun _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      (fun _ _ _ _ _ _ _ _ _ _ he h1 h2 => by
        cases he; rw [hgp] at h1; cases h1; rw [hadt] at h2; cases h2; rw [hkind]; intro hk; cases hk)
      (fun _ _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      hsz (.structAdt hstruct hres hrl htrs hgp hadt hkind hct hnone hnb hnu htup hnp hlen1 hlen2
        hno_enum hlay hcf hnotOp hdecl hmc hwf)
  | @enumAdt id_s rs ts cs trs id tyApps cArgs trArgs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hres hrl htrs hgp hadt hkind hct hnone hnb hnu henum hnp hno_struct hex_v hlay_v hcompat_v
      hnotOp hdecl hmc hwf _ =>
    by_cases hsome : ∃ vid d, (enumVariantFieldSymTys? env.krate id_s vid d rs ts cs trs).isSome = true
    · refine hbase (.adt id_s rs ts cs trs) (.poly id tyApps cArgs trArgs) (Or.inr hsome)
        (fun _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
        (fun _ _ _ _ _ _ _ _ _ _ he h1 h2 => by
          cases he; rw [hgp] at h1; cases h1; rw [hadt] at h2; cases h2; rw [hkind]; intro hk; cases hk)
        (fun _ _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
        hsz (.enumAdt hres hrl htrs hgp hadt hkind hct hnone hnb hnu henum hnp hno_struct hex_v
          hlay_v hcompat_v hnotOp hdecl hmc hwf)
    · have hall_none : ∀ vid d, enumVariantFieldSymTys? env.krate id_s vid d rs ts cs trs = none := fun vid d => by
        cases he : enumVariantFieldSymTys? env.krate id_s vid d rs ts cs trs with
        | none => rfl | some _ => exact False.elim (hsome ⟨vid, d, by simp [he]⟩)
      exact False.elim (symCtxTraversesSized_leafOrOpaque_false env hne (τ := .adt id_s rs ts cs trs)
        (Or.inr ⟨hno_struct, hall_none⟩) hsz)
  | array hres hrl htrs hgp harr hlay_a hlay_e hal hfit hres_el hty_el hlen hcomp_el hwf _ =>
    refine hbase _ _ trivial
      (fun _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      (fun _ _ _ _ _ _ _ _ _ _ he h1 _ => by cases he; rw [hgp] at h1; cases h1)
      (fun _ _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      hsz (.array hres hrl htrs hgp harr hlay_a hlay_e hal hfit hres_el hty_el hlen hcomp_el hwf)
  | refMut hres hrl htrs hgp hlay hcomp_in hwf _ =>
    refine hbase _ _ trivial
      (fun _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      (fun _ _ _ _ _ _ _ _ _ _ he h1 _ => by cases he; rw [hgp] at h1; cases h1)
      (fun _ _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      hsz (.refMut hres hrl htrs hgp hlay hcomp_in hwf)
  | box hres hrl htrs hgp hlay hcomp_in hwf _ =>
    refine hbase _ _ trivial
      (fun _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      (fun _ _ _ _ _ _ _ _ _ _ he h1 _ => by cases he; rw [hgp] at h1; cases h1)
      (fun _ _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      hsz (.box hres hrl htrs hgp hlay hcomp_in hwf)
  | adtBox hres hrl htrs hgp hadt hna hct hnone hbox ht0 hlay hcomp_in hwf _ =>
    refine hbase _ _ trivial
      (fun _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      (fun _ _ _ _ _ _ _ _ _ _ he h1 h2 => by
        cases he; rw [hgp] at h1; cases h1; rw [hadt] at h2; cases h2; exact hna _)
      (fun _ _ _ _ _ _ he h => by cases he; rw [hgp] at h; cases h)
      hsz (.adtBox hres hrl htrs hgp hadt hna hct hnone hbox ht0 hlay hcomp_in hwf)
  | hiResolved hleaf₀ heq₀ =>
    exact False.elim (symCtxTraversesSized_leafOrOpaque_false env hne (hleaf₀.of_regionShapeEq heq₀) hsz)
  | refShr | rawPtr | fnPtr | never | slice =>
    exact False.elim (symCtxTraversesSized_nonContainer_false env hne trivial hsz)
  | unsafeCell hno_s hno_e =>
    exact False.elim (symCtxTraversesSized_leafOrOpaque_false env hne
      (τ := .adt _ _ _ _ _) (Or.inr ⟨hno_s, hno_e⟩) hsz)

private def OphNoAddrFocusGoal (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (C : SymValCtx) : Prop :=
  ∀ (τ : SymTy) (t_root : TyApp) (F : BorShrFracMap) (v_llbc : LLBCVal),
    C.insideLoanShr = false → SymCtxTraversesSized env C τ → SymTyAppCompat env τ t_root →
    ((evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
    ∃ (t' : TyApp) (p? : Option MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal)
      (repl : LLBCVal → LLBCVal),
      ⌜SymTyAppCompat env τ_sub t' ∧ OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl⌝ ∗
      SymCtxOptPlaceTrace env L C τ t_root v_llbc t' p? v_sub ∗
      OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? v_sub ∗
      (∀ u, OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? u -∗
        (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt (repl u)) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc)

private theorem oph_noAddr_step_tuple (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (ih_c : OphNoAddrFocusGoal env L Γ Γ_symB S γt v_hole C_i) :
    OphNoAddrFocusGoal env L Γ Γ_symB S γt v_hole (.tuple pre C_i post) :=
  fun τ t_root F v_llbc hns hsz hcomp => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine oph_noAddr_focus_peel env L Γ Γ_symB S γt (by simp) hns F v_hole v_llbc
      (fun τ_c t_c hbare hnoTV hnoAl hnoPat hsz_c hcomp_c => ?_) hsz hcomp
    cases hcomp_c with
    | typeVar _ _ _ hgp => exact False.elim (hnoTV _ _ _ _ _ rfl hgp)
    | adtAlias _ _ _ hgp hadt hk => exact False.elim (hnoAl _ _ _ _ _ _ _ _ _ _ rfl hgp hadt hk)
    | patternPoly _ _ _ hgp => exact False.elim (hnoPat _ _ _ _ _ _ rfl hgp)
    | patternSym => exact False.elim hbare
    | hiResolved hleaf₀ heq₀ =>
      exact False.elim (symCtxTraversesSized_leafOrOpaque_false env (by simp)
        (hleaf₀.of_regionShapeEq heq₀) hsz_c)
    | array | refMut | box | adtBox | refShr | rawPtr | fnPtr | never | slice =>
      unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c
    | unsafeCell hno_s _ =>
      unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore, hno_s] at hsz_c
    | enumAdt _ _ _ _ _ _ _ _ _ _ _ _ hno_s =>
      unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore, hno_s] at hsz_c
    | @structTuple τs id tyApps cArgs trArgs _ _ _ _ tArgs _ trArgs'
        adt fields mConsts' rTraits' _ _ hres hrl htrs hgp hadt hkind hct
        hnone hnotBox hnotUC htup _ _ hlen2 _ hcompat_fields =>
      iintro ⟨Hown, Hfrac⟩
      cases hv : v_llbc with
      | tuple vs =>
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F
          (pre ++ C_i.plug v_hole :: post) τs vs).mp $$ Hfrac with ⟨%⟨hτs_len, hvs_len⟩, Hlist⟩
        have hlt : pre.length < τs.length := by rw [← hτs_len]; simp
        obtain ⟨τ_mid, hτ_mid⟩ : ∃ m, τs[pre.length]? = some m :=
          ⟨τs[pre.length], List.getElem?_eq_getElem hlt⟩
        obtain ⟨τ_pre, τ_post, rfl, hτ_pre⟩ := ovs_split_list_eq hτ_mid
        have hτ_post : τ_post.length = post.length := by
          simp only [List.length_append, List.length_cons] at hτs_len; omega
        have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
        obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m :=
          ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
        obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := ovs_split_list_eq hv_mid
        have hvs_post : vs_post.length = post.length := by
          simp only [List.length_append, List.length_cons] at hvs_len; omega
        have hlt_f : pre.length < fields.length := hlen2 ▸ hlt
        let fieldApps := fields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
        have hlt_fa : pre.length < fieldApps.length := by simp [fieldApps, hlt_f]
        obtain ⟨ti, hti⟩ : ∃ t, fieldApps[pre.length]? = some t :=
          ⟨fieldApps[pre.length], List.getElem?_eq_getElem hlt_fa⟩
        obtain ⟨f_pre, f_post, hfa_eq, hf_pre⟩ := ovs_split_list_eq hti
        have hcomp_i := hcompat_fields pre.length τ_mid ti (by simp [hτ_pre]) hti
        have hsz_i : SymCtxTraversesSized env C_i τ_mid := by
          simpa [SymCtxTraversesSized, ovsStripPatternsCore, hτ_pre] using hsz_c
        irevert Hown
        rw [evalTyAppPreds_poly_ownNoAddr_struct env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
          hnone hnotBox hnotUC htup γt (vs_pre ++ v_mid :: vs_post)]
        iintro ⟨%hlen_fvs, HnoList⟩
        irevert HnoList
        rw [show fields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) = fieldApps from rfl, hfa_eq]
        iintro HnoList
        icases (evalOwnNoAddrList_focus env.hκ.toInstCtx γt (hf_pre.trans hvs_pre.symm)) $$
          HnoList with ⟨Hown_mid, Hwand_outer⟩
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mp $$ Hlist with
          ⟨Hfrac_mid, Hfrac_pre, Hfrac_post⟩
        irevert Hfrac_mid; rw [Nat.zero_add]; iintro Hfrac_mid
        have ih := ih_c τ_mid ti (F.atIdx pre.length) v_mid hns_i hsz_i hcomp_i
        icases ih $$ [Hown_mid Hfrac_mid] with
          ⟨%t', %p?, %τ_sub, %v_sub, %repl_i, %⟨hc', hsh'⟩, #Htr_i, Ht', Hw_i, Hfrac_mid'⟩
        · iframe Hown_mid Hfrac_mid
        iexists t', p?, τ_sub, v_sub, (fun u => .tuple (vs_pre ++ repl_i u :: vs_post))
        isplitr; · ipureintro; exact ⟨hc', .tuple hτ_pre hτ_post hvs_pre hvs_post hsh'⟩
        isplitr
        · dsimp only [SymCtxOptPlaceTrace]
          iexists τ_mid, ti, (vs_pre ++ v_mid :: vs_post), v_mid
          isplitr
          · ipureintro; exact ⟨by simp [SymCtxStepTy?, ovsStripPatternsCore, hτ_pre], rfl, by simp [hvs_pre]⟩
          iexact Htr_i
        isplitl [Ht']; · iexact Ht'
        isplitl [Hwand_outer Hw_i]
        · iintro %u Hu
          rw [evalTyAppPreds_poly_ownNoAddr_struct env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
            hnone hnotBox hnotUC htup γt (vs_pre ++ repl_i u :: vs_post)]
          isplitr; · { ipureintro; simpa [hvs_pre] using hlen_fvs }
          rw [show fields.map (fun fid => TyApp.poly fid
            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) = fieldApps from rfl, hfa_eq]
          iapply Hwand_outer; iapply Hw_i; iexact Hu
        · iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F
            (pre ++ C_i.plug v_hole :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post)).mpr
          isplitr; · ipureintro; exact ⟨hτs_len, hvs_len⟩
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mpr
          rw [Nat.zero_add]; iframe Hfrac_mid' Hfrac_pre Hfrac_post
      | _ =>
        iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        iapply (ovs_ownValLoanFrac_tuple_of_not_tuple env L Γ Γ_symB S γt F _ (.tuple _) v_llbc
          (fun _ _ h => by cases h) (fun vs h => by rw [hv] at h; cases h))
        rw [hv]; iexact Hfrac
    | @structAdt id_s rs ts cs trs fTys id tyApps cArgs trArgs _ _ _ _ tArgs
        _ trArgs' adt fields mConsts' rTraits' _ _ hstruct hres hrl htrs
        hgp hadt hkind hct hnone hnotBox hnotUC htup _ _ hlen2 _ _ hcompat_fields =>
      iintro ⟨Hown, Hfrac⟩
      cases hv : v_llbc with
      | tuple vs =>
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F
          (pre ++ C_i.plug v_hole :: post) id_s rs ts cs trs vs hstruct).mp $$ Hfrac with
          ⟨%⟨hf_len, hvs_len⟩, Hlist⟩
        have hlt : pre.length < fTys.length := by rw [← hf_len]; simp
        obtain ⟨τ_mid, hτ_mid⟩ : ∃ m, fTys[pre.length]? = some m :=
          ⟨fTys[pre.length], List.getElem?_eq_getElem hlt⟩
        obtain ⟨τ_pre, τ_post, hft_eq, hτ_pre⟩ := ovs_split_list_eq hτ_mid
        have hstruct' := hstruct; rw [hft_eq] at hstruct'
        have hτ_post : τ_post.length = post.length := by
          rw [hft_eq] at hf_len; simp only [List.length_append, List.length_cons] at hf_len; omega
        have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
        obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m :=
          ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
        obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := ovs_split_list_eq hv_mid
        have hvs_post : vs_post.length = post.length := by
          simp only [List.length_append, List.length_cons] at hvs_len; omega
        have hlt_f : pre.length < fields.length := hlen2 ▸ hlt
        let fieldApps := fields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
        have hlt_fa : pre.length < fieldApps.length := by simp [fieldApps, hlt_f]
        obtain ⟨ti, hti⟩ : ∃ t, fieldApps[pre.length]? = some t :=
          ⟨fieldApps[pre.length], List.getElem?_eq_getElem hlt_fa⟩
        obtain ⟨f_pre, f_post, hfa_eq, hf_pre⟩ := ovs_split_list_eq hti
        have hcomp_i := hcompat_fields pre.length τ_mid ti hτ_mid hti
        have hsz_i : SymCtxTraversesSized env C_i τ_mid :=
          symCtxTraversesSized_tuple_adt_step env hsz_c hstruct hτ_mid
        irevert Hown
        rw [evalTyAppPreds_poly_ownNoAddr_struct env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
          hnone hnotBox hnotUC htup γt (vs_pre ++ v_mid :: vs_post)]
        iintro ⟨%hlen_fvs, HnoList⟩
        irevert HnoList
        rw [show fields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) = fieldApps from rfl, hfa_eq]
        iintro HnoList
        icases (evalOwnNoAddrList_focus env.hκ.toInstCtx γt (hf_pre.trans hvs_pre.symm)) $$
          HnoList with ⟨Hown_mid, Hwand_outer⟩
        irevert Hlist; rw [hft_eq]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mp $$ Hlist with
          ⟨Hfrac_mid, Hfrac_pre, Hfrac_post⟩
        irevert Hfrac_mid; rw [Nat.zero_add]; iintro Hfrac_mid
        have ih := ih_c τ_mid ti (F.atIdx pre.length) v_mid hns_i hsz_i hcomp_i
        icases ih $$ [Hown_mid Hfrac_mid] with
          ⟨%t', %p?, %τ_sub, %v_sub, %repl_i, %⟨hc', hsh'⟩, #Htr_i, Ht', Hw_i, Hfrac_mid'⟩
        · iframe Hown_mid Hfrac_mid
        iexists t', p?, τ_sub, v_sub, (fun u => .tuple (vs_pre ++ repl_i u :: vs_post))
        isplitr; · ipureintro; exact ⟨hc', .struct hstruct' hτ_pre hτ_post hvs_pre hvs_post hsh'⟩
        isplitr
        · dsimp only [SymCtxOptPlaceTrace]
          iexists τ_mid, ti, (vs_pre ++ v_mid :: vs_post), v_mid
          isplitr
          · ipureintro; exact ⟨by simp [SymCtxStepTy?, ovsStripPatternsCore, hstruct, hτ_mid], rfl, by simp [hvs_pre]⟩
          iexact Htr_i
        isplitl [Ht']; · iexact Ht'
        isplitl [Hwand_outer Hw_i]
        · iintro %u Hu
          rw [evalTyAppPreds_poly_ownNoAddr_struct env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
            hnone hnotBox hnotUC htup γt (vs_pre ++ repl_i u :: vs_post)]
          isplitr; · { ipureintro; simpa [hvs_pre] using hlen_fvs }
          rw [show fields.map (fun fid => TyApp.poly fid
            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) = fieldApps from rfl, hfa_eq]
          iapply Hwand_outer; iapply Hw_i; iexact Hu
        · iapply (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F
            (pre ++ C_i.plug v_hole :: post) id_s rs ts cs trs (vs_pre ++ v_mid :: vs_post) hstruct').mpr
          isplitr; · ipureintro; exact ⟨by simpa [hft_eq] using hf_len, hvs_len⟩
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mpr
          rw [Nat.zero_add]; iframe Hfrac_mid' Hfrac_pre Hfrac_post
      | _ =>
        iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        iapply (ovs_ownValLoanFrac_tuple_of_not_tuple env L Γ Γ_symB S γt F _ (.adt _ _ _ _ _) v_llbc
          (fun _ _ h => by cases h) (fun vs h => by rw [hv] at h; cases h))
        rw [hv]; iexact Hfrac

private theorem oph_noAddr_step_variant (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (tid : TypeDeclId) (vid : VariantId) (disc : Int)
    (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (ih_c : OphNoAddrFocusGoal env L Γ Γ_symB S γt v_hole C_i) :
    OphNoAddrFocusGoal env L Γ Γ_symB S γt v_hole (.variant tid vid disc pre C_i post) :=
  fun τ t_root F v_llbc hns hsz hcomp => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine oph_noAddr_focus_peel env L Γ Γ_symB S γt (by simp) hns F v_hole v_llbc
      (fun τ_c t_c hbare hnoTV hnoAl hnoPat hsz_c hcomp_c => ?_) hsz hcomp
    cases hcomp_c with
    | typeVar _ _ _ hgp => exact False.elim (hnoTV _ _ _ _ _ rfl hgp)
    | adtAlias _ _ _ hgp hadt hk => exact False.elim (hnoAl _ _ _ _ _ _ _ _ _ _ rfl hgp hadt hk)
    | patternPoly _ _ _ hgp => exact False.elim (hnoPat _ _ _ _ _ _ rfl hgp)
    | patternSym => exact False.elim hbare
    | hiResolved hleaf₀ heq₀ =>
      exact False.elim (symCtxTraversesSized_leafOrOpaque_false env (by simp)
        (hleaf₀.of_regionShapeEq heq₀) hsz_c)
    | structTuple | array | refMut | box | adtBox | refShr | rawPtr | fnPtr | never | slice =>
      unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c
    | unsafeCell _ hno_e =>
      unfold SymCtxTraversesSized at hsz_c; dsimp only [ovsStripPatternsCore] at hsz_c
      rcases hsz_c with ⟨_, hsz_c⟩
      split at hsz_c
      · rename_i htid; rw [htid] at hsz_c; simp [hno_e] at hsz_c
      · exact False.elim hsz_c
    | structAdt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hno_e =>
      unfold SymCtxTraversesSized at hsz_c; dsimp only [ovsStripPatternsCore] at hsz_c
      rcases hsz_c with ⟨_, hsz_c⟩
      split at hsz_c
      · rename_i htid; rw [htid] at hsz_c; simp [hno_e] at hsz_c
      · exact False.elim hsz_c
    | @enumAdt id_s rs ts cs trs id tyApps cArgs trArgs _ _ _ _ tArgs
        _ trArgs' adt _ mConsts' rTraits' _ _ _ _ _
        hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum _ _ hex_v _ hcompat_v =>
      iintro ⟨Hown, Hfrac⟩
      have hid_eq : tid = id_s := by
        unfold SymCtxTraversesSized at hsz_c; dsimp only [ovsStripPatternsCore] at hsz_c
        by_cases h : tid = id_s
        · exact h
        · simp [h] at hsz_c
      subst hid_eq
      have henum_some : ∃ vTys, enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs = some vTys := by
        unfold SymCtxTraversesSized at hsz_c; dsimp only [ovsStripPatternsCore] at hsz_c
        simp only [↓reduceIte] at hsz_c
        cases he : enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
        | none => simp [he] at hsz_c
        | some vTys => exact ⟨vTys, rfl⟩
      obtain ⟨vTys, henum_ty⟩ := henum_some
      obtain ⟨vName, vFields, var, vSized, vHead, hvf, hvm, hvty, _, hlen2⟩ := hex_v vid disc vTys henum_ty
      cases hv : v_llbc with
      | variant d' vs =>
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (ovs_ownValLoanFrac_variant_disc_eq env L Γ Γ_symB S γt F tid vid disc d'
          (pre ++ C_i.plug v_hole :: post) rs ts cs trs vs) $$ Hfrac with %hdisc_eq
        subst hdisc_eq
        icases (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc
          (pre ++ C_i.plug v_hole :: post) rs ts cs trs vs henum_ty).mp $$ Hfrac with
          ⟨%⟨hf_len, hvs_len⟩, Hlist⟩
        have hlt : pre.length < vTys.length := by rw [← hf_len]; simp
        obtain ⟨τ_mid, hτ_mid⟩ : ∃ m, vTys[pre.length]? = some m :=
          ⟨vTys[pre.length], List.getElem?_eq_getElem hlt⟩
        obtain ⟨τ_pre, τ_post, hvt_eq, hτ_pre⟩ := ovs_split_list_eq hτ_mid
        have henum_ty' := henum_ty; rw [hvt_eq] at henum_ty'
        have hτ_post : τ_post.length = post.length := by
          rw [hvt_eq] at hf_len; simp only [List.length_append, List.length_cons] at hf_len; omega
        have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
        obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m :=
          ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
        obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := ovs_split_list_eq hv_mid
        have hvs_post : vs_post.length = post.length := by
          simp only [List.length_append, List.length_cons] at hvs_len; omega
        have hlt_f : pre.length < vFields.length := hlen2 ▸ hlt
        let vFieldApps := vFields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
        have hlt_fa : pre.length < vFieldApps.length := by simp [vFieldApps, hlt_f]
        obtain ⟨ti, hti⟩ : ∃ t, vFieldApps[pre.length]? = some t :=
          ⟨vFieldApps[pre.length], List.getElem?_eq_getElem hlt_fa⟩
        obtain ⟨f_pre, f_post, hfa_eq, hf_pre⟩ := ovs_split_list_eq hti
        have hcomp_i := hcompat_v vid disc vTys vName vFields var vSized vHead henum_ty hvf hvm hvty
          pre.length τ_mid ti hτ_mid hti
        have hsz_i : SymCtxTraversesSized env C_i τ_mid :=
          symCtxTraversesSized_variant_adt_step env hsz_c henum_ty hτ_mid
        irevert Hown
        rw [evalTyAppPreds_poly_ownNoAddr_enum env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
          hnone hnotBox hnotUC henum hvf hvm γt (vs_pre ++ v_mid :: vs_post)]
        iintro ⟨%hlen_fvs, HnoList⟩
        irevert HnoList
        rw [show vFields.map (fun fid => TyApp.poly fid
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) = vFieldApps from rfl, hfa_eq]
        iintro HnoList
        icases (evalOwnNoAddrList_focus env.hκ.toInstCtx γt (hf_pre.trans hvs_pre.symm)) $$
          HnoList with ⟨Hown_mid, Hwand_outer⟩
        irevert Hlist; rw [hvt_eq]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mp $$ Hlist with
          ⟨Hfrac_mid, Hfrac_pre, Hfrac_post⟩
        irevert Hfrac_mid; rw [Nat.zero_add]; iintro Hfrac_mid
        have ih := ih_c τ_mid ti (F.atIdx pre.length) v_mid hns_i hsz_i hcomp_i
        icases ih $$ [Hown_mid Hfrac_mid] with
          ⟨%t', %p?, %τ_sub, %v_sub, %repl_i, %⟨hc', hsh'⟩, #Htr_i, Ht', Hw_i, Hfrac_mid'⟩
        · iframe Hown_mid Hfrac_mid
        iexists t', p?, τ_sub, v_sub, (fun u => .variant disc (vs_pre ++ repl_i u :: vs_post))
        isplitr; · ipureintro; exact ⟨hc', .variant henum_ty' hτ_pre hτ_post hvs_pre hvs_post hsh'⟩
        isplitr
        · dsimp only [SymCtxOptPlaceTrace]
          iexists τ_mid, ti, (vs_pre ++ v_mid :: vs_post), v_mid
          isplitr
          · ipureintro
            exact ⟨by simp [SymCtxStepTy?, ovsStripPatternsCore, henum_ty, hτ_mid], rfl, by simp [hvs_pre]⟩
          iexact Htr_i
        isplitl [Ht']; · iexact Ht'
        isplitl [Hwand_outer Hw_i]
        · iintro %u Hu
          rw [evalTyAppPreds_poly_ownNoAddr_enum env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct
            hnone hnotBox hnotUC henum hvf hvm γt (vs_pre ++ repl_i u :: vs_post)]
          isplitr; · { ipureintro; simpa [hvs_pre] using hlen_fvs }
          rw [show vFields.map (fun fid => TyApp.poly fid
            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) = vFieldApps from rfl, hfa_eq]
          iapply Hwand_outer; iapply Hw_i; iexact Hu
        · iapply (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc
            (pre ++ C_i.plug v_hole :: post) rs ts cs trs (vs_pre ++ v_mid :: vs_post) henum_ty').mpr
          isplitr; · ipureintro; exact ⟨by simpa [hvt_eq] using hf_len, hvs_len⟩
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mpr
          rw [Nat.zero_add]; iframe Hfrac_mid' Hfrac_pre Hfrac_post
      | _ =>
        iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        iapply (ovs_ownValLoanFrac_variant_of_not_variant env L Γ Γ_symB S γt F tid vid disc _
          (.adt _ _ _ _ _) v_llbc (fun _ _ h => by cases h) (fun d vs h => by rw [hv] at h; cases h))
        rw [hv]; iexact Hfrac

private theorem oph_noAddr_step_array (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (et : SymTy) (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (ih_c : OphNoAddrFocusGoal env L Γ Γ_symB S γt v_hole C_i) :
    OphNoAddrFocusGoal env L Γ Γ_symB S γt v_hole (.array et pre C_i post) :=
  fun τ t_root F v_llbc hns hsz hcomp => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine oph_noAddr_focus_peel env L Γ Γ_symB S γt (by simp) hns F v_hole v_llbc
      (fun τ_c t_c hbare hnoTV hnoAl hnoPat hsz_c hcomp_c => ?_) hsz hcomp
    cases hcomp_c with
    | typeVar _ _ _ hgp => exact False.elim (hnoTV _ _ _ _ _ rfl hgp)
    | adtAlias _ _ _ hgp hadt hk => exact False.elim (hnoAl _ _ _ _ _ _ _ _ _ _ rfl hgp hadt hk)
    | patternPoly _ _ _ hgp => exact False.elim (hnoPat _ _ _ _ _ _ rfl hgp)
    | patternSym => exact False.elim hbare
    | hiResolved hleaf₀ heq₀ =>
      exact False.elim (symCtxTraversesSized_leafOrOpaque_false env (by simp)
        (hleaf₀.of_regionShapeEq heq₀) hsz_c)
    | structTuple | structAdt | enumAdt | refMut | box | adtBox
    | refShr | rawPtr | fnPtr | never | slice | unsafeCell =>
      unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c
    | @array elemTy len id tyApps cArgs trArgs _ _ _ _ elem _ _ _
        _ _ _ hres hrl htrs hgp harr _ _ _ _ _ _ _ hcomp_el =>
      iintro ⟨Hown, Hfrac⟩
      cases hv : v_llbc with
      | array vs =>
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et elemTy
          (pre ++ C_i.plug v_hole :: post) len vs).mp $$ Hfrac with ⟨%⟨hlen_es, hvs_len⟩, Hlist⟩
        have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
        obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m :=
          ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
        obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := ovs_split_list_eq hv_mid
        have hvs_post : vs_post.length = post.length := by
          simp only [List.length_append, List.length_cons] at hvs_len; omega
        have hlen_rep : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by
          simp; omega
        have hlen_eq' : len = pre.length + 1 + post.length := hlen_es.symm.trans hlen_rep
        have hvs_len' : (vs_pre ++ v_mid :: vs_post).length = pre.length + 1 + post.length := by
          simp [hvs_pre, hvs_post]; omega
        irevert Hown
        rw [evalTyAppPreds_poly_ownNoAddr_array env.hκ.toInstCtx hres hrl htrs hgp harr γt
          (vs_pre ++ v_mid :: vs_post)]
        iintro ⟨%hlen_mC, HnoList⟩
        irevert HnoList
        rw [hvs_len', ovs_replicate_split (TyApp.poly elem tyApps cArgs trArgs) pre.length post.length]
        iintro HnoList
        icases (evalOwnNoAddrList_focus env.hκ.toInstCtx γt (by simp [hvs_pre])) $$
          HnoList with ⟨Hown_mid, Hwand_outer⟩
        irevert Hlist
        rw [hlen_rep, ovs_replicate_split elemTy pre.length post.length]
        iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
          vs_pre v_mid vs_post (by simp) hvs_pre).mp $$ Hlist with ⟨Hfrac_mid, Hfrac_pre, Hfrac_post⟩
        irevert Hfrac_mid; rw [Nat.zero_add]; iintro Hfrac_mid
        have hsz_i : SymCtxTraversesSized env C_i elemTy := symCtxTraversesSized_array_step env hsz_c
        have ih := ih_c elemTy (.poly elem tyApps cArgs trArgs) (F.atIdx pre.length) v_mid hns_i hsz_i hcomp_el
        icases ih $$ [Hown_mid Hfrac_mid] with
          ⟨%t', %p?, %τ_sub, %v_sub, %repl_i, %⟨hc', hsh'⟩, #Htr_i, Ht', Hw_i, Hfrac_mid'⟩
        · iframe Hown_mid Hfrac_mid
        iexists t', p?, τ_sub, v_sub, (fun u => .array (vs_pre ++ repl_i u :: vs_post))
        isplitr
        · ipureintro; refine ⟨hc', ?_⟩; rw [hlen_eq']; exact .array hvs_pre hvs_post hsh'
        isplitr
        · dsimp only [SymCtxOptPlaceTrace]
          iexists elemTy, (.poly elem tyApps cArgs trArgs), (vs_pre ++ v_mid :: vs_post), v_mid
          isplitr; · { ipureintro; exact ⟨rfl, rfl, by simp [hvs_pre]⟩ }
          iexact Htr_i
        isplitl [Ht']; · iexact Ht'
        isplitl [Hwand_outer Hw_i]
        · iintro %u Hu
          rw [evalTyAppPreds_poly_ownNoAddr_array env.hκ.toInstCtx hres hrl htrs hgp harr γt
            (vs_pre ++ repl_i u :: vs_post)]
          isplitr; · { ipureintro; simpa [hvs_pre] using hlen_mC }
          have hlen_u : (vs_pre ++ repl_i u :: vs_post).length = pre.length + 1 + post.length := by
            simp [hvs_pre, hvs_post]; omega
          rw [hlen_u, ovs_replicate_split (TyApp.poly elem tyApps cArgs trArgs) pre.length post.length]
          iapply Hwand_outer; iapply Hw_i; iexact Hu
        · iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et elemTy
            (pre ++ C_i.plug v_hole :: post) len (vs_pre ++ v_mid :: vs_post)).mpr
          isplitr; · ipureintro; exact ⟨hlen_es, hvs_len⟩
          rw [hlen_rep, ovs_replicate_split elemTy pre.length post.length]
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
            vs_pre v_mid vs_post (by simp) hvs_pre).mpr
          rw [Nat.zero_add]; iframe Hfrac_mid' Hfrac_pre Hfrac_post
      | _ =>
        iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        iapply (ovs_ownValLoanFrac_array_of_not_array env L Γ Γ_symB S γt F et _ (.array _ _) v_llbc
          (fun _ _ h => by cases h) (fun vs h => by rw [hv] at h; cases h))
        rw [hv]; iexact Hfrac

private theorem oph_noAddr_step_box (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (C_i : SymValCtx) :
    OphNoAddrFocusGoal env L Γ Γ_symB S γt v_hole (.box C_i) :=
  fun τ t_root F v_llbc hns hsz hcomp => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine oph_noAddr_focus_peel env L Γ Γ_symB S γt (by simp) hns F v_hole v_llbc
      (fun τ_c t_c hbare hnoTV hnoAl hnoPat hsz_c hcomp_c => ?_) hsz hcomp
    cases hcomp_c with
    | typeVar _ _ _ hgp => exact False.elim (hnoTV _ _ _ _ _ rfl hgp)
    | adtAlias _ _ _ hgp hadt hk => exact False.elim (hnoAl _ _ _ _ _ _ _ _ _ _ rfl hgp hadt hk)
    | patternPoly _ _ _ hgp => exact False.elim (hnoPat _ _ _ _ _ _ rfl hgp)
    | patternSym => exact False.elim hbare
    | hiResolved hleaf₀ heq₀ =>
      exact False.elim (symCtxTraversesSized_leafOrOpaque_false env (by simp)
        (hleaf₀.of_regionShapeEq heq₀) hsz_c)
    | structTuple | structAdt | enumAdt | array | refMut
    | refShr | rawPtr | fnPtr | never | slice | unsafeCell =>
      unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c
    | @box innerTy id tyApps cArgs trArgs _ _ _ inner _ _ _ hres hrl htrs hgp _ hcomp_in =>
      obtain ⟨rty_c, hrc⟩ := hcomp_in.resolve?_ok
      iintro ⟨Hown, Hfrac⟩
      cases hv : v_llbc with
      | box p_heap inner_v =>
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).mp $$
          Hfrac with Hfrac_in
        icases (evalTyAppPreds_box_acc_ownNoAddr_trace env.hκ.toInstCtx hres hrl htrs hgp hrc
          γt p_heap inner_v) $$ Hown with
          ⟨%bid, %subSz, %subAl, %hpure, #Hinfo, #Hlive, Hown_in, Hwand_outer⟩
        have hsz_i : SymCtxTraversesSized env C_i innerTy := by
          simpa [SymCtxTraversesSized, ovsStripPatternsCore] using hsz_c
        have ih := ovs_ownValPlace_focus_and_shape env L Γ Γ_symB S γt
          C_i innerTy (.poly inner tyApps cArgs trArgs) p_heap F.atInner v_hole inner_v hns_i hsz_i hcomp_in
        icases ih $$ [Hown_in Hfrac_in] with
          ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hsh'⟩, #Htr_i, Ht', Hw_i, Hfrac_in'⟩
        · iframe Hown_in Hfrac_in
        iexists t', some p', τ_sub, v_sub, (fun u => .box p_heap (repl_i u))
        isplitr; · ipureintro; exact ⟨hc', .box hsh'⟩
        isplitr
        · dsimp only [SymCtxOptPlaceTrace]
          iexists innerTy, (.poly inner tyApps cArgs trArgs), p_heap, p', inner_v, bid, rty_c, subSz, subAl
          isplitr
          · ipureintro
            exact ⟨rfl, rfl, rfl, hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2.1, hpure.2.2.2.2.1,
              hrc, hpure.2.2.2.2.2⟩
          · iframe Hinfo Hlive Htr_i
        isplitl [Ht']; · iexact Ht'
        isplitl [Hwand_outer Hw_i]
        · iintro %u Hu; iapply Hwand_outer; iapply Hw_i; iexact Hu
        · iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).mpr
          iexact Hfrac_in'
      | _ =>
        iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        iapply (ovs_ownValLoanFrac_box_of_not_box env L Γ Γ_symB S γt F _ (.box _) v_llbc
          (fun _ _ h => by cases h) (fun p v h => by rw [hv] at h; cases h))
        rw [hv]; iexact Hfrac
    | @adtBox innerTy id tyApps cArgs trArgs _ _ _ _ _ _ _ _ _ _ inner _ _
        hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0 _ hcomp_in =>
      obtain ⟨rty_c, hrc⟩ := hcomp_in.resolve?_ok
      iintro ⟨Hown, Hfrac⟩
      cases hv : v_llbc with
      | box p_heap inner_v =>
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).mp $$
          Hfrac with Hfrac_in
        icases (evalTyAppPreds_adtBox_acc_ownNoAddr_trace env.hκ.toInstCtx hres hrl htrs hgp hadt hnotAlias hct
          hnone hbox ht0 hrc γt p_heap inner_v) $$ Hown with
          ⟨%bid, %subSz, %subAl, %hpure, #Hinfo, #Hlive, Hown_in, Hwand_outer⟩
        have hsz_i : SymCtxTraversesSized env C_i innerTy := by
          simpa [SymCtxTraversesSized, ovsStripPatternsCore] using hsz_c
        have ih := ovs_ownValPlace_focus_and_shape env L Γ Γ_symB S γt
          C_i innerTy (.poly inner tyApps cArgs trArgs) p_heap F.atInner v_hole inner_v hns_i hsz_i hcomp_in
        icases ih $$ [Hown_in Hfrac_in] with
          ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hsh'⟩, #Htr_i, Ht', Hw_i, Hfrac_in'⟩
        · iframe Hown_in Hfrac_in
        iexists t', some p', τ_sub, v_sub, (fun u => .box p_heap (repl_i u))
        isplitr; · ipureintro; exact ⟨hc', .box hsh'⟩
        isplitr
        · dsimp only [SymCtxOptPlaceTrace]
          iexists innerTy, (.poly inner tyApps cArgs trArgs), p_heap, p', inner_v, bid, rty_c, subSz, subAl
          isplitr
          · ipureintro
            exact ⟨rfl, rfl, rfl, hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2.1, hpure.2.2.2.2.1,
              hrc, hpure.2.2.2.2.2⟩
          · iframe Hinfo Hlive Htr_i
        isplitl [Ht']; · iexact Ht'
        isplitl [Hwand_outer Hw_i]
        · iintro %u Hu; iapply Hwand_outer; iapply Hw_i; iexact Hu
        · iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).mpr
          iexact Hfrac_in'
      | _ =>
        iexfalso; irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        iapply (ovs_ownValLoanFrac_box_of_not_box env L Γ Γ_symB S γt F _ (.box _) v_llbc
          (fun _ _ h => by cases h) (fun p v h => by rw [hv] at h; cases h))
        rw [hv]; iexact Hfrac

private theorem oph_noAddr_step_borrowMut (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (v_hole : SymVal) (ℓ : LLBC.Loan) (C_i : SymValCtx) :
    OphNoAddrFocusGoal env L Γ Γ_symB S γt v_hole (.borrowMut ℓ C_i) :=
  fun τ t_root F v_llbc hns hsz hcomp => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    refine oph_noAddr_focus_peel env L Γ Γ_symB S γt (by simp) hns F v_hole v_llbc
      (fun τ_c t_c hbare hnoTV hnoAl hnoPat hsz_c hcomp_c => ?_) hsz hcomp
    cases hcomp_c with
    | typeVar _ _ _ hgp => exact False.elim (hnoTV _ _ _ _ _ rfl hgp)
    | adtAlias _ _ _ hgp hadt hk => exact False.elim (hnoAl _ _ _ _ _ _ _ _ _ _ rfl hgp hadt hk)
    | patternPoly _ _ _ hgp => exact False.elim (hnoPat _ _ _ _ _ _ rfl hgp)
    | patternSym => exact False.elim hbare
    | hiResolved hleaf₀ heq₀ =>
      exact False.elim (symCtxTraversesSized_leafOrOpaque_false env (by simp)
        (hleaf₀.of_regionShapeEq heq₀) hsz_c)
    | structTuple | structAdt | enumAdt | array | box | adtBox
    | refShr | rawPtr | fnPtr | never | slice | unsafeCell =>
      unfold SymCtxTraversesSized at hsz_c; simp [ovsStripPatternsCore] at hsz_c
    | @refMut ρ innerTy id tyApps cArgs trArgs _ _ _ inner _ _ hres hrl htrs hgp _ hcomp_in =>
      obtain ⟨rty_c, hrc⟩ := hcomp_in.resolve?_ok
      iintro ⟨Hown, Hfrac⟩
      have hsz_pair : isUnsizedTarget env innerTy = false ∧ SymCtxTraversesSized env C_i innerTy := by
        unfold SymCtxTraversesSized at hsz_c; simp only [ovsStripPatternsCore] at hsz_c; exact hsz_c
      irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
      icases (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ
          (C_i.plug v_hole) ρ innerTy v_llbc hsz_pair.1).mp $$ Hfrac with
        ⟨%v_in, %hv_eq, Hfrac_in⟩
      subst hv_eq
      icases (evalTyAppPreds_borrowMut_acc_ownNoAddr env.hκ.toInstCtx hres hrl htrs hgp γt (L ℓ) v_in) $$
        Hown with ⟨%p_mid, #Haddr, Hown_in, Hwand_outer⟩
      have ih := ovs_ownValPlace_focus_and_shape env L Γ Γ_symB S γt
        C_i innerTy (.poly inner tyApps cArgs trArgs) p_mid F.atInner v_hole v_in
        hns_i hsz_pair.2 hcomp_in
      icases ih $$ [Hown_in Hfrac_in] with
        ⟨%t', %p', %τ_sub, %v_sub, %repl_i, %⟨hc', hsh'⟩, #Htr_i, Ht', Hw_i, Hfrac_in'⟩
      · iframe Hown_in Hfrac_in
      iexists t', some p', τ_sub, v_sub, (fun u => .borrowMut (L ℓ) (repl_i u))
      isplitr; · ipureintro; exact ⟨hc', .borrowMut hsz_pair.1 hsh'⟩
      isplitr
      · dsimp only [SymCtxOptPlaceTrace]
        iexists innerTy, (.poly inner tyApps cArgs trArgs), p_mid, p', v_in, rty_c
        isplitr; · { ipureintro; exact ⟨rfl, hcomp_in, rfl, rfl, hrc⟩ }
        iframe Haddr Htr_i
      isplitl [Ht']; · iexact Ht'
      isplitl [Hwand_outer Hw_i]
      · iintro %u Hu; iapply Hwand_outer; iapply Hw_i; iexact Hu
      · iapply (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ
          (C_i.plug v_hole) ρ innerTy (.borrowMut (L ℓ) v_in) hsz_pair.1).mpr
        iexists v_in; isplitr; · { ipureintro; rfl }; iexact Hfrac_in'

private theorem ovs_ownValNoAddr_focus_and_shape (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (C : SymValCtx) (τ : SymTy) (t_root : TyApp)
    (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal)
    (hns : C.insideLoanShr = false) (hsz : SymCtxTraversesSized env C τ)
    (hcomp : SymTyAppCompat env τ t_root) :
    (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
    ∃ (t' : TyApp) (p? : Option MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal)
      (repl : LLBCVal → LLBCVal),
      ⌜SymTyAppCompat env τ_sub t' ∧ OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl⌝ ∗
      SymCtxOptPlaceTrace env L C τ t_root v_llbc t' p? v_sub ∗
      OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? v_sub ∗
      (∀ u, OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? u -∗
        (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt (repl u)) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc := by
  suffices h : OphNoAddrFocusGoal env L Γ Γ_symB S γt v_hole C from
    h τ t_root F v_llbc hns hsz hcomp
  clear hns hsz hcomp τ t_root F v_llbc
  induction C with
  | hole =>
    intro τ t_root _ v_llbc _ _ hcomp
    iintro ⟨Hown, Hfrac⟩; iexists t_root, none, τ, v_llbc, id
    isplitr; · ipureintro; exact ⟨hcomp, .hole τ v_llbc⟩
    isplitr; · { unfold SymCtxOptPlaceTrace; ipureintro; exact ⟨rfl, rfl, rfl⟩ }
    isplitl [Hown]; · iexact Hown
    isplitl []; · { iintro %u Hu; dsimp only [id]; iexact Hu }; iexact Hfrac
  | loanShr _ _ _ => intro _ _ _ _ hns' _ _; simp [SymValCtx.insideLoanShr] at hns'
  | slice _ _ _ _ _ => intro _ _ _ _ _ hsz' _; exact False.elim (symCtxTraversesSized_slice_false env hsz')
  | tuple pre C_i post ih_c => exact oph_noAddr_step_tuple env L Γ Γ_symB S γt v_hole pre C_i post ih_c
  | variant tid vid disc pre C_i post ih_c =>
    exact oph_noAddr_step_variant env L Γ Γ_symB S γt v_hole tid vid disc pre C_i post ih_c
  | array et pre C_i post ih_c => exact oph_noAddr_step_array env L Γ Γ_symB S γt v_hole et pre C_i post ih_c
  | box C_i _ => exact oph_noAddr_step_box env L Γ Γ_symB S γt v_hole C_i
  | borrowMut ℓ C_i _ => exact oph_noAddr_step_borrowMut env L Γ Γ_symB S γt v_hole ℓ C_i

/-- `[P1-1]`, `[P1-2]` Primary unaddressed 1-hole focusing theorem (`anonHole u C`, arbitrary `C`
    with `C.insideLoanShr = false` and `SymCtxTraversesSized`):
    - Exposes exact `(repl : LLBCVal → LLBCVal)`, `OwnValCtxShape`, and persistent
      `SymCtxOptPlaceTrace env L C t_root v_llbc t' p? v_sub`.
    - Closing wand produces exact `(repl v_sub')`. -/
theorem OwnValNoAddr_hole_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C : SymValCtx} {τ : SymTy} {t_root : TyApp}
    {F : BorShrFracMap} {v_sym v_hole : SymVal} {v_llbc : LLBCVal}
    (hns : C.insideLoanShr = false) (hsz : SymCtxTraversesSized env C τ)
    (hcomp : SymTyAppCompat env τ t_root) (hplug : v_sym = C.plug v_hole) :
    (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      ∃ (t' : TyApp) (p? : Option MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜SymTyAppCompat env τ_sub t' ∧ OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl⌝ ∗
        SymCtxOptPlaceTrace env L C τ t_root v_llbc t' p? v_sub ∗
        OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? v_sub ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt (repl v_sub') ∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ (repl v_sub')) := by
  subst hplug; iintro H
  icases (ovs_ownValNoAddr_focus_and_shape env L Γ Γ_symB S γt C τ t_root F v_hole v_llbc
    hns hsz hcomp) $$ H with ⟨%t', %p?, %τ_sub, %v_sub, %repl, %⟨hc', hsh'⟩, #Htr, Ht', Hwand_pl, Hfrac⟩
  icases (OwnValLoanFrac_focus_ctx hsh' Γ Γ_symB γt F v_hole) $$ Hfrac with ⟨Hfrac_sub, Hwand_fr⟩
  iexists t', p?, τ_sub, v_sub, repl
  isplitr; · { ipureintro; exact ⟨hc', hsh'⟩ }; isplitr; · { iexact Htr }
  isplitl [Ht']; · { iexact Ht' }; isplitl [Hfrac_sub]; · iexact Hfrac_sub
  iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hu_pl Hu_fr
  isplitl [Hwand_pl Hu_pl]; · { iapply Hwand_pl; iexact Hu_pl }
  · iapply Hwand_fr; · { ipureintro; exact hctx }; · iexact Hu_fr

/-- Existential-output convenience corollary of `OwnValNoAddr_hole_acc`. -/
theorem OwnValNoAddr_hole_acc_any (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C : SymValCtx} {τ : SymTy} {t_root : TyApp}
    {F : BorShrFracMap} {v_sym v_hole : SymVal} {v_llbc : LLBCVal}
    (hns : C.insideLoanShr = false) (hsz : SymCtxTraversesSized env C τ)
    (hcomp : SymTyAppCompat env τ t_root) (hplug : v_sym = C.plug v_hole) :
    (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      ∃ (t' : TyApp) (p? : Option MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal),
        ⌜SymTyAppCompat env τ_sub t'⌝ ∗
        SymCtxOptPlaceTrace env L C τ t_root v_llbc t' p? v_sub ∗
        OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? v_sub ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          ∃ v_llbc' : LLBCVal,
            (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt v_llbc' ∗
            OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ v_llbc') := by
  refine (OwnValNoAddr_hole_acc env L Γ Γ_symB S γt hns hsz hcomp hplug).trans ?_
  iintro ⟨%t', %p?, %τ_sub, %v_sub, %repl, %⟨hc', _⟩, #Htr, Ht', Hfr, Hw⟩
  iexists t', p?, τ_sub, v_sub; isplitr; · { ipureintro; exact hc' }; isplitr; · { iexact Htr }
  isplitl [Ht']; · { iexact Ht' }; isplitl [Hfr]; · iexact Hfr
  iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hu_pl Hu_fr
  iexists (repl v_sub'); iapply Hw $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hu_pl Hu_fr

private theorem oph_ctxShape_borrowMut_hole {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {ℓ : LLBC.Loan} {τ τ_sub : SymTy} {v_llbc v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hsh : OwnValCtxShape env L S (.borrowMut ℓ .hole) τ v_llbc τ_sub v_sub repl) :
    isUnsizedTarget env τ_sub = false ∧ v_llbc = .borrowMut (L ℓ) v_sub ∧
      repl = fun u => .borrowMut (L ℓ) u := by
  generalize hC : SymValCtx.borrowMut ℓ .hole = C at hsh
  induction hsh with
  | pattern _ _ _ ih => exact ih hC
  | borrowMut hsized hinner =>
    injection hC with hℓ hhole; subst hℓ
    have hinner' : OwnValCtxShape env L S .hole _ _ _ _ _ := hhole ▸ hinner
    cases hinner' with
    | hole => exact ⟨hsized, rfl, rfl⟩
    | pattern hne_h => exact absurd rfl hne_h
  | _ => cases hC

/-- `[P1-1]` Extract `(L ℓ ↦addr p_bor) ∗ (evalTyAppPreds ... t_in).ownPlace γt p_bor v_in` from a
    sized unaddressed `SymVal.borrowMut ℓ v_hole` anon entry under constrained `SymTyAppCompat env`. -/
theorem OwnAnonPolySlot_borrowMut_extract (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {ℓ : LLBC.Loan} {v_hole : SymVal} {τ : SymTy} {t_root : TyApp}
    {F : BorShrFracMap} {v_llbc : LLBCVal}
    (hsz : SymCtxTraversesSized env (.borrowMut ℓ .hole) τ)
    (hcomp : SymTyAppCompat env τ t_root) :
    (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ v_hole) τ v_llbc ⊢@{IProp GF}
      ∃ (t_in : TyApp) (p_bor : MrPlace) (innerTy : SymTy) (v_in : LLBCVal),
        ⌜SymTyAppCompat env innerTy t_in ∧
          v_llbc = .borrowMut (L ℓ) v_in ∧
          isUnsizedTarget env innerTy = false⌝ ∗
        ((L ℓ) ↦addr p_bor) ∗
        (evalTyAppPreds env.hκ.toInstCtx t_in).ownPlace γt p_bor v_in ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.atInner v_hole innerTy v_in ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_in' : BorShrFracMap) (v_hole' : SymVal) (v_in' : LLBCVal),
          ⌜L' ℓ = L ℓ⌝ -∗
          (evalTyAppPreds env.hκ.toInstCtx t_in).ownPlace γt p_bor v_in' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_in' v_hole' innerTy v_in' -∗
          (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt (.borrowMut (L ℓ) v_in') ∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx (.borrowMut ℓ .hole) F_in')
            (.borrowMut ℓ v_hole') τ (.borrowMut (L ℓ) v_in')) := by
  refine (OwnValNoAddr_hole_acc env L Γ Γ_symB S γt (C := .borrowMut ℓ .hole)
    rfl hsz hcomp rfl).trans ?_
  iintro ⟨%t', %p?, %innerTy, %v_sub, %repl, %⟨hc', hsh⟩, #Htr, Hown, Hfr, Hw⟩
  obtain ⟨huns, hv_eq, hrepl⟩ := oph_ctxShape_borrowMut_hole hsh
  iunfold SymCtxOptPlaceTrace at Htr
  icases Htr with ⟨%_, %t_mid, %p_bor, %p_out, %v_in, %_, %⟨_, _, hp_eq, _, _⟩, #Haddr, #Htr_h⟩
  iunfold SymCtxPlaceTrace at Htr_h
  icases Htr_h with %⟨_, hp_out, hv_sub⟩
  subst hp_eq hp_out hv_sub hrepl
  irevert Hfr; rw [BorShrFracMap.atCtx_borrowMut, BorShrFracMap.atCtx_hole]; iintro Hfr
  iexists t', p_out, innerTy, v_sub
  isplitr; · { ipureintro; exact ⟨hc', hv_eq, huns⟩ }; isplitr; · { iexact Haddr }
  isplitl [Hown]; · { iexact Hown }; isplitl [Hfr]; · iexact Hfr
  iintro %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %hL' Hu_pl Hu_fr
  have hpres : OvsCtxPreserves (.borrowMut ℓ .hole) L L' Γ Γ' Γ_symB Γ_symB' S S' := by
    refine ⟨fun ℓ' hm => ?_, fun _ hm => ?_, fun _ hm => ?_, fun _ _ hm => ?_, fun _ hm => ?_⟩
    · simp [loansInCtx, collectInCtx] at hm; subst hm; exact hL'
    all_goals simp [symsInCtx, symBsInCtx, shrLoansInCtx, shrBorrowsInCtx, resBorrowsInCtx, collectInCtx] at hm
  ihave Hres := Hw $$ %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %hpres Hu_pl Hu_fr
  irevert Hres; dsimp only [SymValCtx.plug]; iintro Hres; iexact Hres

end UnaddressedHoleFocusing

/-! ## Section 4: `[P2-1]` Unsized `&mut [T]` Companion Focusing Helpers -/

section UnsizedSliceBorrowFocusing

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Associativity of `BorShrFracMap.plugPath` across path concatenation `p₁ ++ p₂`. -/
theorem BorShrFracMap.plugPath_append :
    ∀ (p₁ p₂ : List Nat) (F F_h : BorShrFracMap),
      F.plugPath p₁ ((F.atPath p₁).plugPath p₂ F_h) = F.plugPath (p₁ ++ p₂) F_h
  | [], p₂, F, F_h => by
    apply congrArg BorShrFracMap.mk; funext p ℓ
    dsimp only [BorShrFracMap.plugPath, BorShrFracMap.atPath]; simp
  | k :: p₁, p₂, F, F_h => by
    apply congrArg BorShrFracMap.mk; funext p ℓ
    cases p with
    | nil =>
      dsimp only [BorShrFracMap.plugPath, List.cons_append, List.length_cons, List.take]; simp
    | cons j p' =>
      by_cases hjk : j = k
      · subst hjk
        have ih := congrArg (fun M => M.get? p' ℓ)
          (BorShrFracMap.plugPath_append p₁ p₂ (F.atIdx j) F_h)
        have hat : (F.atIdx j).atPath p₁ = F.atPath (j :: p₁) := by
          apply congrArg BorShrFracMap.mk; funext q m; rfl
        rw [hat] at ih
        dsimp only [BorShrFracMap.plugPath, BorShrFracMap.atIdx] at ih ⊢
        simp only [List.cons_append, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
        by_cases h1 : (p'.take p₁.length == p₁) = true
        · have hp1 : p'.take p₁.length = p₁ := beq_iff_eq.mp h1
          have hb1 : ((j :: p'.take p₁.length) == (j :: p₁)) = true := by simp [hp1]
          by_cases h2 : (p'.take (p₁ ++ p₂).length == p₁ ++ p₂) = true
          · have hp2 : p'.take (p₁ ++ p₂).length = p₁ ++ p₂ := beq_iff_eq.mp h2
            have hb2 : ((j :: p'.take (p₁ ++ p₂).length) == (j :: (p₁ ++ p₂))) = true := by
              rw [hp2]; exact beq_self_eq_true _
            simpa only [h1, h2, hb1, hb2, ↓reduceIte] using ih
          · have hn2 : p'.take (p₁ ++ p₂).length ≠ p₁ ++ p₂ := fun he => h2 (beq_iff_eq.mpr he)
            have hf2 : (p'.take (p₁ ++ p₂).length == p₁ ++ p₂) = false := Bool.eq_false_iff.mpr h2
            have hb2 : ((j :: p'.take (p₁ ++ p₂).length) == (j :: (p₁ ++ p₂))) = false :=
              beq_false_of_ne (fun he => hn2 (List.cons.inj he).2)
            simpa only [h1, hf2, hb1, hb2, Bool.false_eq_true, ↓reduceIte] using ih
        · have hn1 : p'.take p₁.length ≠ p₁ := fun he => h1 (beq_iff_eq.mpr he)
          have hb1 : ((j :: p'.take p₁.length) == (j :: p₁)) = false :=
            beq_false_of_ne (fun he => hn1 (List.cons.inj he).2)
          have hn2 : p'.take (p₁ ++ p₂).length ≠ p₁ ++ p₂ := by
            intro he
            have htk := congrArg (List.take p₁.length) he
            simp only [List.length_append, List.take_take, Nat.min_eq_left (Nat.le_add_right _ _),
              List.take_left] at htk
            exact hn1 htk
          have hb2 : ((j :: p'.take (p₁ ++ p₂).length) == (j :: (p₁ ++ p₂))) = false :=
            beq_false_of_ne (fun he => hn2 (List.cons.inj he).2)
          simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
      · dsimp only [BorShrFracMap.plugPath]
        simp only [List.cons_append, List.length_cons, List.take_succ_cons]
        have hb1 : ((j :: p'.take p₁.length) == (k :: p₁)) = false :=
          beq_false_of_ne (fun he => hjk (List.cons.inj he).1)
        have hb2 : ((j :: p'.take (p₁ ++ p₂).length) == (k :: (p₁ ++ p₂))) = false :=
          beq_false_of_ne (fun he => hjk (List.cons.inj he).1)
        simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]

theorem BorShrFracMap.plugCtx_comp (C₁ C₂ : SymValCtx) (F F_h : BorShrFracMap) :
    F.plugCtx C₁ ((F.atCtx C₁).plugCtx C₂ F_h) = F.plugCtx (C₁.comp C₂) F_h := by
  simp only [BorShrFracMap.plugCtx, BorShrFracMap.atCtx, symValCtxPath_comp,
    BorShrFracMap.plugPath_append]

/-- Decompose `OvsCtxPreserves (C₁.comp C₂)` into `OvsCtxPreserves C₁` and `OvsCtxPreserves C₂`. -/
theorem OvsCtxPreserves_comp_split {C₁ C₂ : SymValCtx}
    {L L' : LLBC.Loan → LLBC.Loan} {Γ Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc}
    (h : OvsCtxPreserves (C₁.comp C₂) L L' Γ Γ' Γ_symB Γ_symB' S S') :
    OvsCtxPreserves C₁ L L' Γ Γ' Γ_symB Γ_symB' S S' ∧
      OvsCtxPreserves C₂ L L' Γ Γ' Γ_symB Γ_symB' S S' := by
  rcases h with ⟨hL, hΓ, hΓB, hExt, hS⟩
  have ml : ∀ {f : SymVal → List Nat} {bm ls : LLBC.Loan → List Nat} {x : Nat},
      x ∈ collectInCtx f bm ls C₁ → x ∈ collectInCtx f bm ls (C₁.comp C₂) := fun hx =>
    (collectInCtx_comp_perm _ _ _ C₁ C₂).mem_iff.mpr (List.mem_append_left _ hx)
  have mr : ∀ {f : SymVal → List Nat} {bm ls : LLBC.Loan → List Nat} {x : Nat},
      x ∈ collectInCtx f bm ls C₂ → x ∈ collectInCtx f bm ls (C₁.comp C₂) := fun hx =>
    (collectInCtx_comp_perm _ _ _ C₁ C₂).mem_iff.mpr (List.mem_append_right _ hx)
  refine ⟨⟨fun _ hm => hL _ (ml hm), fun _ hm => hΓ _ (ml hm), fun _ hm => hΓB _ (ml hm),
    fun _ _ hm => hExt _ _ (ml hm), fun _ ho => hS _ ?_⟩,
    ⟨fun _ hm => hL _ (mr hm), fun _ hm => hΓ _ (mr hm), fun _ hm => hΓB _ (mr hm),
    fun _ _ hm => hExt _ _ (mr hm), fun _ ho => hS _ ?_⟩⟩
  · rcases ho with h1 | h2 | h3
    · exact Or.inl (ml h1)
    · exact Or.inr (Or.inl (ml h2))
    · exact Or.inr (Or.inr (ml h3))
  · rcases ho with h1 | h2 | h3
    · exact Or.inl (mr h1)
    · exact Or.inr (Or.inl (mr h2))
    · exact Or.inr (Or.inr (mr h3))

private theorem oph_leafOrOpaque_not_strip_refMut {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hlo : SymTyIsLeafOrOpaque krate opaqueAdts τ) {ρ : RegionVar} {innerTy : SymTy}
    (h : ovsStripPatternsCore τ = .ref ρ innerTy .Mut) : False := by
  cases τ with
  | pattern _ _ => exact hlo
  | ref _ _ rk => cases rk with | Mut => exact hlo | Shared => cases h
  | _ => cases h

private theorem oph_slice_match_of_eq_len (inner inner' : SymVal) (p' : MrPlace) (N : Nat) :
    (match inner with | .slice _ es => es.length = N | _ => True) →
    p'.ptr.metadata = some (.ElementCount (Int.ofNat N)) →
    (∀ elemTy' es', inner' = .slice elemTy' es' →
      (∃ elemTy es, inner = .slice elemTy es ∧ es'.length = es.length) ∨
        p'.ptr.metadata = some (.ElementCount (Int.ofNat es'.length))) →
    (match inner' with | .slice _ es => es.length = N | _ => True) := by
  intro h1 hm h2
  cases inner' with
  | slice elemTy' es' =>
    rcases h2 elemTy' es' rfl with ⟨elemTy, es, rfl, heq⟩ | hm'
    · simpa [heq] using h1
    · rw [hm] at hm'
      exact (Int.ofNat.inj (_root_.MiniRust.PointerMeta.ElementCount.inj (Option.some.inj hm'))).symm
  | _ => trivial

/-- `[P2-1]` Unsized counterpart of `OwnAnonPolySlot_borrowMut_extract` for unaddressed
    `SymVal.borrowMut ℓ v_hole` anon entries with unsized pointee (`env.resolveSem? innerTy = some I`,
    `I.resolvedTy.pointee.layout.isSized = false`), e.g. `&mut [T]`:
    extracts `v_llbc = .borrowRes ℓ_w`, `(ℓ_w ↦addr p_wide)`, the native-or-wide array-to-slice
    coercion witness (`⌜ℓ_w = L ℓ⌝ ∨ ∃ p_thin N ...`), `I.ownPlace γt p_wide v_in`,
    `OwnValLoanFrac ... F.atInner v_hole innerTy v_in`, and a closing wand. -/
theorem OwnAnonPolySlot_borrowMut_unsized_extract (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {ℓ : LLBC.Loan} {v_hole : SymVal} {τ : SymTy} {t_root : TyApp}
    {ρ : RegionVar} {innerTy : SymTy} {I : SemTyInterp T GF pc}
    {F : BorShrFracMap} {v_llbc : LLBCVal}
    (hstrip : ovsStripPatternsCore τ = .ref ρ innerTy .Mut)
    (hsem : env.resolveSem? innerTy = some I)
    (hunsized : I.resolvedTy.pointee.layout.isSized = false)
    (hcomp : SymTyAppCompat env τ t_root) :
    (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ v_hole) τ v_llbc ⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (p_wide : MrPlace) (t_in : TyApp) (v_in : LLBCVal),
        ⌜SymTyAppCompat env innerTy t_in ∧ v_llbc = .borrowRes ℓ_w⌝ ∗
        (ℓ_w ↦addr p_wide) ∗
        (⌜ℓ_w = L ℓ⌝ ∨
          ∃ (p_thin : MrPlace) (N : Nat) (arrMiniTy : _root_.MiniRust.Ty)
              (id : AllocId) (off : Offset),
            (L ℓ ↦addr p_thin) ∗
            place_meta T p_thin arrMiniTy id off ∗
            ⌜p_thin.ptr.metadata = none ∧
              p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
              p_wide.aligned = p_thin.aligned ∧
              (match v_hole with | .slice _ es => es.length = N | _ => True) ∧
              (∀ elemMiniTy, I.resolvedTy.ty = .Slice elemMiniTy →
                arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝) ∗
        I.ownPlace γt p_wide v_in ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.atInner v_hole innerTy v_in ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_in' : BorShrFracMap) (v_hole' : SymVal) (v_in' : LLBCVal),
          ⌜L' ℓ = L ℓ ∧
            (∀ elemTy' es', v_hole' = .slice elemTy' es' →
              (∃ elemTy es, v_hole = .slice elemTy es ∧ es'.length = es.length) ∨
                p_wide.ptr.metadata = some (.ElementCount (Int.ofNat es'.length)))⌝ -∗
          I.ownPlace γt p_wide v_in' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_in' v_hole' innerTy v_in' -∗
          (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt (.borrowRes ℓ_w) ∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx (.borrowMut ℓ .hole) F_in')
            (.borrowMut ℓ v_hole') τ (.borrowRes ℓ_w)) := by
  have hnot_bm := ovs_plug_not_outer_of_ne_hole (C := .borrowMut ℓ .hole) (v_hole := v_hole) (by simp) rfl
  induction hcomp with
  | @typeVar τ_a _ _ _ _ _ _ _ _ _ hres hrl htrs hgp harg _ _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    have hpeek := ovs_ownValLoanFrac_ne_outer_peek env L Γ Γ_symB S γt
      (C := .borrowMut ℓ .hole) (v_hole := v_hole) (by simp) rfl τ_a F v_llbc
    dsimp only [SymValCtx.plug] at hpeek
    icases hpeek $$ Hfrac with ⟨%⟨hne_v, hno_v⟩, Hfrac⟩
    irevert Hown
    rw [evalTyAppPreds_poly_ownNoAddr_typeVar_core env.hκ.toInstCtx hres hrl htrs hgp harg γt hne_v hno_v]
    iintro Hown
    icases ih hstrip $$ [Hown Hfrac] with
      ⟨%ℓ_w, %p_wide, %t_in, %v_in, %⟨hc_in, hv_eq⟩, #Haddr, Hdisj, Hpl, Hfr, Hw⟩
    · iframe Hown Hfrac
    iexists ℓ_w, p_wide, t_in, v_in
    isplitr; · { ipureintro; exact ⟨hc_in, hv_eq⟩ }; isplitr; · { iexact Haddr }
    isplitl [Hdisj]; · { iexact Hdisj }; isplitl [Hpl]; · { iexact Hpl }; isplitl [Hfr]; · iexact Hfr
    iintro %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %hpres Hpl' Hfr'
    icases Hw $$ %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %hpres Hpl' Hfr' with ⟨Hown', Hfr_out⟩
    isplitl [Hown']
    · iapply (ovs_eq_entails (evalTyAppPreds_poly_ownNoAddr_typeVar_core env.hκ.toInstCtx hres hrl htrs hgp harg γt
        (v := .borrowRes ℓ_w) (by intro h; cases h) ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩).symm)
      iexact Hown'
    · iexact Hfr_out
  | @adtAlias τ_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres hrl htrs hgp hadt hkind hct hres_mid _ hfuelNA _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    have hpeek := ovs_ownValLoanFrac_ne_outer_peek env L Γ Γ_symB S γt
      (C := .borrowMut ℓ .hole) (v_hole := v_hole) (by simp) rfl τ_a F v_llbc
    dsimp only [SymValCtx.plug] at hpeek
    icases hpeek $$ Hfrac with ⟨%⟨hne_v, hno_v⟩, Hfrac⟩
    have hown_eq := evalTyAppPreds_poly_ownNoAddr_adtAlias_core env.hκ.toInstCtx
      hres hrl htrs hgp hadt hkind hct hres_mid γt hne_v hno_v
    dsimp only at hown_eq
    icases ih hstrip $$ [Hown Hfrac] with
      ⟨%ℓ_w, %p_wide, %t_in, %v_in, %⟨hc_in, hv_eq⟩, #Haddr, Hdisj, Hpl, Hfr, Hw⟩
    · isplitl [Hown]; · { iapply (hfuelNA γt v_llbc).mp; rw [← hown_eq]; iexact Hown }; iexact Hfrac
    iexists ℓ_w, p_wide, t_in, v_in
    isplitr; · { ipureintro; exact ⟨hc_in, hv_eq⟩ }; isplitr; · { iexact Haddr }
    isplitl [Hdisj]; · { iexact Hdisj }; isplitl [Hpl]; · { iexact Hpl }; isplitl [Hfr]; · iexact Hfr
    iintro %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %hpres Hpl' Hfr'
    icases Hw $$ %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %hpres Hpl' Hfr' with ⟨Hown', Hfr_out⟩
    isplitl [Hown']
    · have hown_u := evalTyAppPreds_poly_ownNoAddr_adtAlias_core env.hκ.toInstCtx
        hres hrl htrs hgp hadt hkind hct hres_mid γt
        (v := .borrowRes ℓ_w) (by intro h; cases h) ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
      dsimp only at hown_u; iapply (ovs_eq_entails hown_u.symm)
      iapply (hfuelNA γt (.borrowRes ℓ_w)).mpr; iexact Hown'
    · iexact Hfr_out
  | patternPoly _ _ _ _ _ _ _ hfNA _ _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    icases ih hstrip $$ [Hown Hfrac] with
      ⟨%ℓ_w, %p_wide, %t_in, %v_in, %⟨hc_in, hv_eq⟩, #Haddr, Hdisj, Hpl, Hfr, Hw⟩
    · isplitl [Hown]; · { iapply (hfNA γt v_llbc).mp; iexact Hown }; iexact Hfrac
    iexists ℓ_w, p_wide, t_in, v_in
    isplitr; · { ipureintro; exact ⟨hc_in, hv_eq⟩ }; isplitr; · { iexact Haddr }
    isplitl [Hdisj]; · { iexact Hdisj }; isplitl [Hpl]; · { iexact Hpl }; isplitl [Hfr]; · iexact Hfr
    iintro %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %hpres Hpl' Hfr'
    icases Hw $$ %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %hpres Hpl' Hfr' with ⟨Hown', Hfr_out⟩
    isplitl [Hown']; · { iapply (hfNA γt (.borrowRes ℓ_w)).mpr; iexact Hown' }; · iexact Hfr_out
  | @patternSym base pat _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    have hstrip_b : ovsStripPatternsCore base = .ref ρ innerTy .Mut := by simpa [ovsStripPatternsCore] using hstrip
    icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.borrowMut ℓ v_hole) base pat v_llbc
      hnot_bm).mp $$ Hfrac with Hfrac_b
    icases ih hstrip_b $$ [Hown Hfrac_b] with
      ⟨%ℓ_w, %p_wide, %t_in, %v_in, %⟨hc_in, hv_eq⟩, #Haddr, Hdisj, Hpl, Hfr, Hw⟩
    · iframe Hown Hfrac_b
    iexists ℓ_w, p_wide, t_in, v_in
    isplitr; · { ipureintro; exact ⟨hc_in, hv_eq⟩ }; isplitr; · { iexact Haddr }
    isplitl [Hdisj]; · { iexact Hdisj }; isplitl [Hpl]; · { iexact Hpl }; isplitl [Hfr]; · iexact Hfr
    iintro %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %hpres Hpl' Hfr'
    icases Hw $$ %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %hpres Hpl' Hfr' with ⟨Hown', Hfr_out⟩
    isplitl [Hown']; · iexact Hown'
    · iapply (OwnValLoanFrac_pattern_iff env L' Γ' Γ_symB' S' γt
        (F.plugCtx (.borrowMut ℓ .hole) F_in') (.borrowMut ℓ v_hole') base pat (.borrowRes ℓ_w)
        (ovs_plug_not_outer_of_ne_hole (C := .borrowMut ℓ .hole) (v_hole := v_hole') (by simp) rfl)).mpr
      iexact Hfr_out
  | @refMut ρ₀ innerTy₀ id tyApps cArgs trArgs _ _ _ inner _ _ hres hrl htrs hgp _ hcomp_in =>
    dsimp only [ovsStripPatternsCore] at hstrip
    injection hstrip with hρ hty; subst hρ hty
    iintro ⟨_, Hfrac⟩
    icases (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ v_hole ρ₀ innerTy₀
      v_llbc hsem hunsized).mp $$ Hfrac with
      ⟨%ℓ_w, %p_wide, %v_in, %hv_eq, #Haddr, Hdisj, Hpl, Hin⟩
    iexists ℓ_w, p_wide, (.poly inner tyApps cArgs trArgs), v_in
    isplitr; · ipureintro; exact ⟨hcomp_in, hv_eq⟩
    isplitr; · iexact Haddr
    icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %aid, %off, #Ha_thin, #Hpm, %hpw⟩⟩
    · isplitr; · { ileft; ipureintro; exact heq }
      isplitl [Hpl]; · iexact Hpl
      isplitl [Hin]; · iexact Hin
      iintro %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %⟨hLℓ, _⟩ Hpl' Hin'
      isplitr [Hpl' Hin']
      · rw [evalTyAppPreds_poly_ownNoAddr_refMut_borrowRes env.hκ.toInstCtx hres hrl htrs hgp γt ℓ_w]
        itrivial
      · have heq' : ℓ_w = L' ℓ := heq.trans hLℓ.symm
        rw [heq']
        iapply (OwnValLoanFrac_borrowMut_unsized_of_native env L' Γ' Γ_symB' S' γt
          (F.plugCtx (.borrowMut ℓ .hole) F_in') ℓ v_hole' ρ₀ innerTy₀ p_wide v_in' hsem hunsized)
        isplitr; · { rw [← heq']; iexact Haddr }
        isplitl [Hpl']; · iexact Hpl'
        have heq_f : (F.plugCtx (.borrowMut ℓ .hole) F_in').atInner = F_in' :=
          (BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 .hole F F_in').trans
            (BorShrFracMap.plugCtx_hole (F.atIdx 0) F_in')
        rw [heq_f]; iexact Hin'
    · isplitr
      · iright; iexists p_thin, N, arrMiniTy, aid, off
        isplitr; · iexact Ha_thin
        isplitr; · iexact Hpm
        ipureintro; exact hpw
      isplitl [Hpl]; · iexact Hpl
      isplitl [Hin]; · iexact Hin
      iintro %L' %Γ' %Γ_symB' %S' %F_in' %v_hole' %v_in' %⟨hLℓ, hsliceLen⟩ Hpl' Hin'
      isplitr [Hpl' Hin']
      · rw [evalTyAppPreds_poly_ownNoAddr_refMut_borrowRes env.hκ.toInstCtx hres hrl htrs hgp γt ℓ_w]
        itrivial
      · have hpm_wide : p_wide.ptr.metadata = some (.ElementCount (Int.ofNat N)) := by
          rw [hpw.2.1]; simp [ThinPointer.widen]
        have hlen' := oph_slice_match_of_eq_len v_hole v_hole' p_wide N hpw.2.2.2.1 hpm_wide hsliceLen
        iapply (OwnValLoanFrac_borrowMut_unsized_of_wide env L' Γ' Γ_symB' S' γt
          (F.plugCtx (.borrowMut ℓ .hole) F_in') ℓ ℓ_w v_hole' ρ₀ innerTy₀ p_thin p_wide N
          arrMiniTy aid off v_in' hsem hunsized hpw.1 hpw.2.1 hpw.2.2.1 hlen' hpw.2.2.2.2)
        isplitr; · iexact Haddr
        isplitr; · { rw [hLℓ]; iexact Ha_thin }
        isplitr; · iexact Hpm
        isplitl [Hpl']; · iexact Hpl'
        have heq_f : (F.plugCtx (.borrowMut ℓ .hole) F_in').atInner = F_in' :=
          (BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 .hole F F_in').trans
            (BorShrFracMap.plugCtx_hole (F.atIdx 0) F_in')
        rw [heq_f]; iexact Hin'
  | hiResolved hleaf₀ heq₀ =>
    exact False.elim (oph_leafOrOpaque_not_strip_refMut (hleaf₀.of_regionShapeEq heq₀) hstrip)
  | structTuple | structAdt | enumAdt | array | box | adtBox
  | refShr | rawPtr | fnPtr | never | slice | unsafeCell => cases hstrip

/-- Placed unsized `&mut T` dereference accessor under constrained `SymTyAppCompat`:
    unpacks `v_ref = .borrowRes ℓ_w`, unifies `(ℓ_w ↦addr p_wide)` across `ownPlace` and
    `OwnValLoanFrac`, holds the fat-pointer `live_place_pts` inside the closing wand, and exposes
    `I.ownPlace γt p_wide v_in ∗ OwnValLoanFrac ... F.atInner v_in_sym innerTy v_in`. -/
theorem OwnPlacedBorrowMutUnsized_deref_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {ℓ : LLBC.Loan} {v_in_sym : SymVal} {τ_ref : SymTy} {t_ref : TyApp} {p_ref : MrPlace}
    {ρ : RegionVar} {innerTy : SymTy} {I : SemTyInterp T GF pc}
    {F : BorShrFracMap} {v_ref : LLBCVal}
    (hstrip : ovsStripPatternsCore τ_ref = .ref ρ innerTy .Mut)
    (hsem : env.resolveSem? innerTy = some I)
    (hunsized : I.resolvedTy.pointee.layout.isSized = false)
    (hcomp : SymTyAppCompat env τ_ref t_ref) :
    (evalTyAppPreds env.hκ.toInstCtx t_ref).ownPlace γt p_ref v_ref ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ v_in_sym) τ_ref v_ref ⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (p_wide : MrPlace) (t_in : TyApp) (v_in : LLBCVal),
        ⌜SymTyAppCompat env innerTy t_in ∧ v_ref = .borrowRes ℓ_w⌝ ∗
        (ℓ_w ↦addr p_wide) ∗
        I.ownPlace γt p_wide v_in ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.atInner v_in_sym innerTy v_in ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_in' : BorShrFracMap) (v_in_sym' : SymVal) (v_in' : LLBCVal),
          ⌜L' ℓ = L ℓ ∧
            (∀ elemTy' es', v_in_sym' = .slice elemTy' es' →
              (∃ elemTy es, v_in_sym = .slice elemTy es ∧ es'.length = es.length) ∨
                p_wide.ptr.metadata = some (.ElementCount (Int.ofNat es'.length)))⌝ -∗
          I.ownPlace γt p_wide v_in' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_in' v_in_sym' innerTy v_in' -∗
          (evalTyAppPreds env.hκ.toInstCtx t_ref).ownPlace γt p_ref (.borrowRes ℓ_w) ∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx (.borrowMut ℓ .hole) F_in')
            (.borrowMut ℓ v_in_sym') τ_ref (.borrowRes ℓ_w)) := by
  have hnot_bm := ovs_plug_not_outer_of_ne_hole (C := .borrowMut ℓ .hole) (v_hole := v_in_sym) (by simp) rfl
  induction hcomp with
  | typeVar hres hrl htrs hgp harg hres_a hsized _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    have hown_a := evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx
      hres hrl htrs hgp harg hres_a hsized γt p_ref v_ref
    icases ih hstrip $$ [Hown Hfrac] with
      ⟨%ℓ_w, %p_wide, %t_in, %v_in, %⟨hc_in, hv_eq⟩, #Haddr, Hpl, Hfr, Hw⟩
    · isplitl [Hown]; · { iapply hown_a.mp; iexact Hown }; iexact Hfrac
    iexists ℓ_w, p_wide, t_in, v_in
    isplitr; · { ipureintro; exact ⟨hc_in, hv_eq⟩ }; isplitr; · { iexact Haddr }
    isplitl [Hpl]; · { iexact Hpl }; isplitl [Hfr]; · iexact Hfr
    iintro %L' %Γ' %Γ_symB' %S' %F_in' %v_in_sym' %v_in' %hpres Hpl' Hfr'
    icases Hw $$ %L' %Γ' %Γ_symB' %S' %F_in' %v_in_sym' %v_in' %hpres Hpl' Hfr' with ⟨Hown', Hfr_out⟩
    isplitl [Hown']
    · iapply (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx
        hres hrl htrs hgp harg hres_a hsized γt p_ref (.borrowRes ℓ_w)).mpr; iexact Hown'
    · iexact Hfr_out
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid hfuelOwn _ _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    have hown_eq := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx
      hres hrl htrs hgp hadt hkind hct hres_mid γt p_ref v_ref
    dsimp only at hown_eq
    icases ih hstrip $$ [Hown Hfrac] with
      ⟨%ℓ_w, %p_wide, %t_in, %v_in, %⟨hc_in, hv_eq⟩, #Haddr, Hpl, Hfr, Hw⟩
    · isplitl [Hown]; · { iapply (hfuelOwn γt p_ref v_ref).mp; rw [← hown_eq]; iexact Hown }; iexact Hfrac
    iexists ℓ_w, p_wide, t_in, v_in
    isplitr; · { ipureintro; exact ⟨hc_in, hv_eq⟩ }; isplitr; · { iexact Haddr }
    isplitl [Hpl]; · { iexact Hpl }; isplitl [Hfr]; · iexact Hfr
    iintro %L' %Γ' %Γ_symB' %S' %F_in' %v_in_sym' %v_in' %hpres Hpl' Hfr'
    icases Hw $$ %L' %Γ' %Γ_symB' %S' %F_in' %v_in_sym' %v_in' %hpres Hpl' Hfr' with ⟨Hown', Hfr_out⟩
    isplitl [Hown']
    · have hown_u := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx
        hres hrl htrs hgp hadt hkind hct hres_mid γt p_ref (.borrowRes ℓ_w)
      dsimp only at hown_u; rw [hown_u]
      iapply (hfuelOwn γt p_ref (.borrowRes ℓ_w)).mpr; iexact Hown'
    · iexact Hfr_out
  | patternPoly _ _ _ _ _ _ hfOwn _ _ _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    icases ih hstrip $$ [Hown Hfrac] with
      ⟨%ℓ_w, %p_wide, %t_in, %v_in, %⟨hc_in, hv_eq⟩, #Haddr, Hpl, Hfr, Hw⟩
    · isplitl [Hown]; · { iapply (hfOwn γt p_ref v_ref).mp; iexact Hown }; iexact Hfrac
    iexists ℓ_w, p_wide, t_in, v_in
    isplitr; · { ipureintro; exact ⟨hc_in, hv_eq⟩ }; isplitr; · { iexact Haddr }
    isplitl [Hpl]; · { iexact Hpl }; isplitl [Hfr]; · iexact Hfr
    iintro %L' %Γ' %Γ_symB' %S' %F_in' %v_in_sym' %v_in' %hpres Hpl' Hfr'
    icases Hw $$ %L' %Γ' %Γ_symB' %S' %F_in' %v_in_sym' %v_in' %hpres Hpl' Hfr' with ⟨Hown', Hfr_out⟩
    isplitl [Hown']; · { iapply (hfOwn γt p_ref (.borrowRes ℓ_w)).mpr; iexact Hown' }; · iexact Hfr_out
  | @patternSym base pat _ _ _ ih =>
    iintro ⟨Hown, Hfrac⟩
    have hstrip_b : ovsStripPatternsCore base = .ref ρ innerTy .Mut := by simpa [ovsStripPatternsCore] using hstrip
    icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.borrowMut ℓ v_in_sym) base pat v_ref
      hnot_bm).mp $$ Hfrac with Hfrac_b
    icases ih hstrip_b $$ [Hown Hfrac_b] with
      ⟨%ℓ_w, %p_wide, %t_in, %v_in, %⟨hc_in, hv_eq⟩, #Haddr, Hpl, Hfr, Hw⟩
    · iframe Hown Hfrac_b
    iexists ℓ_w, p_wide, t_in, v_in
    isplitr; · { ipureintro; exact ⟨hc_in, hv_eq⟩ }; isplitr; · { iexact Haddr }
    isplitl [Hpl]; · { iexact Hpl }; isplitl [Hfr]; · iexact Hfr
    iintro %L' %Γ' %Γ_symB' %S' %F_in' %v_in_sym' %v_in' %hpres Hpl' Hfr'
    icases Hw $$ %L' %Γ' %Γ_symB' %S' %F_in' %v_in_sym' %v_in' %hpres Hpl' Hfr' with ⟨Hown', Hfr_out⟩
    isplitl [Hown']; · iexact Hown'
    · iapply (OwnValLoanFrac_pattern_iff env L' Γ' Γ_symB' S' γt
        (F.plugCtx (.borrowMut ℓ .hole) F_in') (.borrowMut ℓ v_in_sym') base pat (.borrowRes ℓ_w)
        (ovs_plug_not_outer_of_ne_hole (C := .borrowMut ℓ .hole) (v_hole := v_in_sym') (by simp) rfl)).mpr
      iexact Hfr_out
  | @refMut ρ₀ innerTy₀ id tyApps cArgs trArgs _ _ _ inner _ _ hres hrl htrs hgp _ hcomp_in =>
    dsimp only [ovsStripPatternsCore] at hstrip
    injection hstrip with hρ hty; subst hρ hty
    iintro ⟨Hown, Hfrac⟩
    icases (OwnValLoanFrac_focus_borrowMut_unsized env L Γ Γ_symB S γt F ℓ v_in_sym ρ₀ innerTy₀
      v_ref hsem hunsized) $$ Hfrac with ⟨%ℓ_w, %p_wide, %v_in, %hv_eq, #Haddr, Hpl, Hin, Hw_fr⟩
    subst hv_eq
    irevert Hown
    rw [evalTyAppPreds_poly_ownPlace_refMut_borrowRes env.hκ.toInstCtx hres hrl htrs hgp γt p_ref ℓ_w]
    iintro ⟨%p_w', Hpts, #Haddr'⟩
    ihave %hp_eq := loanAddrTok_agree_wand $$ Haddr' Haddr
    subst hp_eq
    iexists ℓ_w, p_w', (.poly inner tyApps cArgs trArgs), v_in
    isplitr; · ipureintro; exact ⟨hcomp_in, rfl⟩
    isplitr; · iexact Haddr
    isplitl [Hpl]; · iexact Hpl
    isplitl [Hin]; · iexact Hin
    iintro %L' %Γ' %Γ_symB' %S' %F_in' %v_in_sym' %v_in' %hpres Hpl' Hin'
    isplitl [Hpts]
    · rw [evalTyAppPreds_poly_ownPlace_refMut_borrowRes env.hκ.toInstCtx hres hrl htrs hgp γt p_ref ℓ_w]
      iexists p_w'; iframe Hpts Haddr
    · dsimp only [BorShrFracMap.plugCtx, symValCtxPath]
      iapply Hw_fr $$ %L' %Γ' %Γ_symB' %S' %F_in' %v_in_sym' %v_in' %hpres Hpl' Hin'
  | hiResolved hleaf₀ heq₀ =>
    exact False.elim (oph_leafOrOpaque_not_strip_refMut (hleaf₀.of_regionShapeEq heq₀) hstrip)
  | structTuple | structAdt | enumAdt | array | box | adtBox
  | refShr | rawPtr | fnPtr | never | slice | unsafeCell => cases hstrip

/-- Multi-step target `SymTy` along a sized context `C : SymValCtx` from `τ : SymTy`. -/
def SymCtxTargetTy? (krate : Crate) : SymValCtx → SymTy → Option SymTy
  | .hole, τ => some τ
  | .slice _ _ _ _, _ | .loanShr _ _, _ => none
  | .tuple pre C_i post, τ => (SymCtxStepTy? krate (.tuple pre C_i post) τ).bind (SymCtxTargetTy? krate C_i)
  | .variant tid vid disc pre C_i post, τ =>
    (SymCtxStepTy? krate (.variant tid vid disc pre C_i post) τ).bind (SymCtxTargetTy? krate C_i)
  | .array et pre C_i post, τ => (SymCtxStepTy? krate (.array et pre C_i post) τ).bind (SymCtxTargetTy? krate C_i)
  | .box C_i, τ => (SymCtxStepTy? krate (.box C_i) τ).bind (SymCtxTargetTy? krate C_i)
  | .borrowMut ℓ C_i, τ => (SymCtxStepTy? krate (.borrowMut ℓ C_i) τ).bind (SymCtxTargetTy? krate C_i)

theorem OwnValCtxShape_target_strip_eq {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ τ_sub τ_tgt : SymTy} {v_llbc v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hsh : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl)
    (htgt : SymCtxTargetTy? env.krate C τ = some τ_tgt) :
    ovsStripPatternsCore τ_sub = ovsStripPatternsCore τ_tgt := by
  induction hsh generalizing τ_tgt with
  | hole => injection htgt with he; subst he; rfl
  | @pattern C_p base pat _ _ _ _ hne _ _ ih =>
    have hpat : SymCtxTargetTy? env.krate C_p (.pattern base pat) = SymCtxTargetTy? env.krate C_p base := by
      cases C_p <;> first | exact absurd rfl hne | simp [SymCtxTargetTy?]
    exact ih (hpat ▸ htgt)
  | @tuple pre C_i _ τ_pre τ_mid τ_post _ _ _ _ _ _ hτ_pre _ _ _ _ ih =>
    have hget : (τ_pre ++ τ_mid :: τ_post)[pre.length]? = some τ_mid := by simp [hτ_pre]
    simp only [SymCtxTargetTy?, SymCtxStepTy?, ovsStripPatternsCore, hget, Option.bind_some] at htgt
    exact ih htgt
  | @struct _ _ _ _ _ pre C_i _ τ_pre τ_mid τ_post _ _ _ _ _ _ hstruct hτ_pre _ _ _ _ ih =>
    have hget : (τ_pre ++ τ_mid :: τ_post)[pre.length]? = some τ_mid := by simp [hτ_pre]
    simp only [SymCtxTargetTy?, SymCtxStepTy?, ovsStripPatternsCore, hstruct, hget, Option.bind_some] at htgt
    exact ih htgt
  | @variant _ _ _ _ _ _ _ pre C_i _ τ_pre τ_mid τ_post _ _ _ _ _ _ henum hτ_pre _ _ _ _ ih =>
    have hget : (τ_pre ++ τ_mid :: τ_post)[pre.length]? = some τ_mid := by simp [hτ_pre]
    simp only [SymCtxTargetTy?, SymCtxStepTy?, ovsStripPatternsCore, ↓reduceIte, henum, hget,
      Option.bind_some] at htgt
    exact ih htgt
  | array _ _ _ ih =>
    simp only [SymCtxTargetTy?, SymCtxStepTy?, ovsStripPatternsCore, Option.bind_some] at htgt
    exact ih htgt
  | box _ ih =>
    simp only [SymCtxTargetTy?, SymCtxStepTy?, ovsStripPatternsCore, Option.bind_some] at htgt
    exact ih htgt
  | borrowMut _ _ ih =>
    simp only [SymCtxTargetTy?, SymCtxStepTy?, ovsStripPatternsCore, Option.bind_some] at htgt
    exact ih htgt
  | slice | loanShrUnpinned => simp [SymCtxTargetTy?] at htgt

private theorem ovs_ownValLoanFrac_slice_shape
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (et elemTy : SymTy) (es : List SymVal)
    (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.slice et es) (.slice elemTy) v_llbc ⊢@{IProp GF}
      ∃ vs : List LLBCVal, ⌜v_llbc = .slice vs ∧ vs.length = es.length⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F (.slice et es) (.slice elemTy) v_llbc := by
  cases v_llbc with
  | slice vs =>
    iintro Hfrac
    icases (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et elemTy es vs).mp $$ Hfrac with
      ⟨%hlen, Hlist⟩
    iexists vs; isplitr; · { ipureintro; exact ⟨rfl, hlen⟩ }
    iapply (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et elemTy es vs).mpr
    isplitr; · { ipureintro; exact hlen }; iexact Hlist
  | _ =>
    unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
    iintro %hf; exact False.elim hf

/-- `[P2-1]` Multi-step 1-hole focusing across an unsized `&mut [T]` borrow + `.slice` element step
    `C = C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))`:
    composes `OwnLocalHole_focus_acc` along `C_outer`, `OwnPlacedBorrowMutUnsized_deref_acc` across
    `&mut [elemTy]`, `ovs_slice_ownPlace_index_acc` + `OwnValLoanFrac_focus_ctx` across `.slice`,
    and `OwnLocalHole_focus_acc` along `C_inner`. -/
theorem OwnUnsizedSliceBorrow_elem_focus_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C_outer C_inner : SymValCtx} {ℓ_s : LLBC.Loan} {et : SymTy} {pre post : List SymVal}
    {τ_root τ_ref_tgt elemTy : SymTy} {ρ : RegionVar}
    {t_root t_elem : TyApp} {p_root : MrPlace}
    {I_elem I_slice : SemTyInterp T GF pc}
    {F : BorShrFracMap} {v_sym v_hole : SymVal} {v_llbc : LLBCVal}
    (hns_out : C_outer.insideLoanShr = false)
    (hsz_out : SymCtxTraversesSized env C_outer τ_root)
    (hcomp_root : SymTyAppCompat env τ_root t_root)
    (htgt : SymCtxTargetTy? env.krate C_outer τ_root = some τ_ref_tgt)
    (href : ovsStripPatternsCore τ_ref_tgt = .ref ρ (.slice elemTy) .Mut)
    (hsem_sl : env.resolveSem? (.slice elemTy) = some I_slice)
    (huns_sl : I_slice.resolvedTy.pointee.layout.isSized = false)
    (br : SliceSemBridge pc I_elem I_slice)
    (hcomp_elem : SymTyAppCompat env elemTy t_elem)
    (hElemCoh : ∀ p_e u, I_elem.ownPlace γt p_e u ⊣⊢@{IProp GF}
      (evalTyAppPreds env.hκ.toInstCtx t_elem).ownPlace γt p_e u)
    (hns_in : C_inner.insideLoanShr = false)
    (hsz_in : SymCtxTraversesSized env C_inner elemTy)
    (hplug : v_sym = (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))).plug v_hole) :
    (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ_root v_llbc ⊢@{IProp GF}
      ∃ (t_ref t' : TyApp) (p_ref p_wide p' : MrPlace) (ℓ_w : LLBC.Loan)
        (_τ_ref τ_sub : SymTy) (v_elem v_sub : LLBCVal),
        ⌜SymTyAppCompat env τ_sub t'⌝ ∗
        SymCtxPlaceTrace env L C_outer τ_root t_root p_root v_llbc t_ref p_ref (.borrowRes ℓ_w) ∗
        (ℓ_w ↦addr p_wide) ∗
        SymCtxPlaceTrace env L C_inner elemTy t_elem
          (sliceElemPlace p_wide br.elem_sz pre.length) v_elem t' p' v_sub ∗
        (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub ∗
        OwnValLoanFrac env L Γ Γ_symB S γt
          (F.atCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))))
          v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post)))
            L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          ∃ v_llbc' : LLBCVal,
            (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root v_llbc' ∗
            OwnValLoanFrac env L' Γ' Γ_symB' S' γt
              (F.plugCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))) F_hole')
              ((C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))).plug v_hole')
              τ_root v_llbc') := by
  have hplug_out : v_sym = C_outer.plug (.borrowMut ℓ_s (.slice et (pre ++ C_inner.plug v_hole :: post))) := by
    rw [hplug, SymValCtx.plug_comp]; rfl
  iintro Hroot
  icases (OwnLocalHole_focus_acc env L Γ Γ_symB S γt hns_out hsz_out hcomp_root hplug_out) $$ Hroot with
    ⟨%t_ref, %p_ref, %τ_ref, %v_ref, %repl_out, %⟨hc_ref, hsh_out⟩, #Htr_out, Hown_ref, Hfr_ref, Hw_out⟩
  have hstrip_ref : ovsStripPatternsCore τ_ref = .ref ρ (.slice elemTy) .Mut :=
    (OwnValCtxShape_target_strip_eq hsh_out htgt).trans href
  icases (OwnPlacedBorrowMutUnsized_deref_acc env L Γ Γ_symB S γt
    hstrip_ref hsem_sl huns_sl hc_ref) $$ [Hown_ref Hfr_ref] with
    ⟨%ℓ_w, %p_wide, %_, %v_slice, %⟨_, hv_ref⟩, #Haddr_w, Hpl_sl, Hfr_sl, Hw_bm⟩
  · iframe Hown_ref Hfr_ref
  subst hv_ref
  icases (ovs_ownValLoanFrac_slice_shape env L Γ Γ_symB S γt (F.atCtx C_outer).atInner
    et elemTy (pre ++ C_inner.plug v_hole :: post) v_slice) $$ Hfr_sl with
    ⟨%vs, %⟨hv_sl, hvs_len⟩, Hfr_sl⟩
  subst hv_sl
  have hlt_vs : pre.length < vs.length := by rw [hvs_len]; simp
  obtain ⟨v_elem, hv_elem⟩ : ∃ m, vs[pre.length]? = some m :=
    ⟨vs[pre.length], List.getElem?_eq_getElem hlt_vs⟩
  obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := ovs_split_list_eq hv_elem
  have hvs_post : vs_post.length = post.length := by
    simp only [List.length_append, List.length_cons] at hvs_len; omega
  have hlt_split : pre.length < (vs_pre ++ v_elem :: vs_post).length := by simp [hvs_pre]
  have hget_elem : (vs_pre ++ v_elem :: vs_post)[pre.length]'hlt_split = v_elem := by
    simp [List.getElem_append_right, hvs_pre]
  icases (ovs_slice_ownPlace_index_acc br γt p_wide (vs_pre ++ v_elem :: vs_post) hlt_split) $$ Hpl_sl with
    ⟨Hpl_el_sem, Hw_sl_pl⟩
  irevert Hpl_el_sem; rw [hget_elem]; iintro Hpl_el_sem
  icases (hElemCoh (sliceElemPlace p_wide br.elem_sz pre.length) v_elem).mp $$ Hpl_el_sem with Hown_el
  have hsh_sl : OwnValCtxShape env L S (.slice et pre .hole post) (.slice elemTy)
      (.slice (vs_pre ++ v_elem :: vs_post)) elemTy v_elem
      (fun u => .slice (vs_pre ++ u :: vs_post)) :=
    .slice hvs_pre hvs_post (.hole elemTy v_elem)
  have hfoc_sl := OwnValLoanFrac_focus_ctx hsh_sl Γ Γ_symB γt (F.atCtx C_outer).atInner (C_inner.plug v_hole)
  dsimp only [SymValCtx.plug] at hfoc_sl
  icases hfoc_sl $$ Hfr_sl with ⟨Hfr_el, Hw_sl_fr⟩
  icases (OwnLocalHole_focus_acc env L Γ Γ_symB S γt hns_in hsz_in hcomp_elem
    (v_sym := C_inner.plug v_hole) (v_hole := v_hole) rfl) $$ [Hown_el Hfr_el] with
    ⟨%t', %p', %τ_sub, %v_sub, %repl_in, %⟨hc', _⟩, #Htr_in, Hown_sub, Hfr_sub, Hw_in⟩
  · iframe Hown_el Hfr_el
  have hat_eq : (((F.atCtx C_outer).atInner).atCtx (.slice et pre .hole post)).atCtx C_inner =
      F.atCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))) := by
    have h1 : (F.atCtx C_outer).atInner = (F.atCtx C_outer).atCtx (.borrowMut ℓ_s .hole) :=
      ((BorShrFracMap.atCtx_borrowMut ℓ_s .hole (F.atCtx C_outer)).trans
        (BorShrFracMap.atCtx_hole _)).symm
    rw [h1, BorShrFracMap.atCtx_comp, BorShrFracMap.atCtx_comp, BorShrFracMap.atCtx_comp]
    rfl
  irevert Hfr_sub; rw [hat_eq]; iintro Hfr_sub
  iexists t_ref, t', p_ref, p_wide, p', ℓ_w, τ_ref, τ_sub, v_elem, v_sub
  isplitr; · { ipureintro; exact hc' }; isplitr; · { iexact Htr_out }
  isplitr; · { iexact Haddr_w }; isplitr; · { iexact Htr_in }
  isplitl [Hown_sub]; · { iexact Hown_sub }; isplitl [Hfr_sub]; · iexact Hfr_sub
  iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx_all Hu_pl Hu_fr
  obtain ⟨hctx_out, hctx_rest⟩ := OvsCtxPreserves_comp_split hctx_all
  have hbm_comp : SymValCtx.borrowMut ℓ_s (.slice et pre C_inner post) =
      (SymValCtx.borrowMut ℓ_s .hole).comp ((SymValCtx.slice et pre .hole post).comp C_inner) := rfl
  rw [hbm_comp] at hctx_rest
  obtain ⟨hctx_bm, hctx_sl_in⟩ := OvsCtxPreserves_comp_split hctx_rest
  obtain ⟨hctx_sl, hctx_in⟩ := OvsCtxPreserves_comp_split hctx_sl_in
  have hL_s : L' ℓ_s = L ℓ_s := hctx_bm.1 ℓ_s (by simp [loansInCtx, collectInCtx])
  icases Hw_in $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx_in Hu_pl Hu_fr with
    ⟨Hown_el', Hfr_el'⟩
  icases (hElemCoh (sliceElemPlace p_wide br.elem_sz pre.length) (repl_in v_sub')).mpr $$ Hown_el' with
    Hpl_el_sem'
  ihave Hpl_sl' := Hw_sl_pl $$ %(repl_in v_sub') Hpl_el_sem'
  have hset_eq : (vs_pre ++ v_elem :: vs_post).set pre.length (repl_in v_sub') =
      vs_pre ++ repl_in v_sub' :: vs_post := by
    rw [← hvs_pre]; exact ovs_list_set_append vs_pre v_elem (repl_in v_sub') vs_post
  irevert Hpl_sl'; rw [hset_eq]; iintro Hpl_sl'
  ihave Hfr_sl' := Hw_sl_fr $$ %L' %Γ' %Γ_symB' %S'
    %((((F.atCtx C_outer).atInner).atCtx (.slice et pre .hole post)).plugCtx C_inner F_hole')
    %(C_inner.plug v_hole') %(repl_in v_sub') %hctx_sl Hfr_el'
  have hpres_bm : L' ℓ_s = L ℓ_s ∧
      (∀ elemTy' es',
        SymVal.slice et (pre ++ C_inner.plug v_hole' :: post) = .slice elemTy' es' →
        (∃ elemTy es,
          SymVal.slice et (pre ++ C_inner.plug v_hole :: post) = .slice elemTy es ∧
          es'.length = es.length) ∨
          p_wide.ptr.metadata = some (.ElementCount (Int.ofNat es'.length))) := by
    refine ⟨hL_s, fun _ _ he => ?_⟩
    injection he with _ hes; subst hes; exact Or.inl ⟨et, _, rfl, by simp⟩
  icases Hw_bm $$ %L' %Γ' %Γ_symB' %S'
    %(((F.atCtx C_outer).atInner).plugCtx (.slice et pre .hole post)
      ((((F.atCtx C_outer).atInner).atCtx (.slice et pre .hole post)).plugCtx C_inner F_hole'))
    %(.slice et (pre ++ C_inner.plug v_hole' :: post))
    %(.slice (vs_pre ++ repl_in v_sub' :: vs_post))
    %hpres_bm Hpl_sl' Hfr_sl' with ⟨Hown_ref', Hfr_ref'⟩
  icases Hw_out $$ %L' %Γ' %Γ_symB' %S'
    %((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole)
      (((F.atCtx C_outer).atInner).plugCtx (.slice et pre .hole post)
        ((((F.atCtx C_outer).atInner).atCtx (.slice et pre .hole post)).plugCtx C_inner F_hole')))
    %(.borrowMut ℓ_s (.slice et (pre ++ C_inner.plug v_hole' :: post)))
    %(.borrowRes ℓ_w) %hctx_out Hown_ref' Hfr_ref' with ⟨Hown_root', Hfr_root'⟩
  have hplug_f :
      F.plugCtx C_outer
        ((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole)
          (((F.atCtx C_outer).atInner).plugCtx (.slice et pre .hole post)
            ((((F.atCtx C_outer).atInner).atCtx (.slice et pre .hole post)).plugCtx C_inner F_hole'))) =
      F.plugCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))) F_hole' := by
    have h1 : (F.atCtx C_outer).atInner = (F.atCtx C_outer).atCtx (.borrowMut ℓ_s .hole) :=
      ((BorShrFracMap.atCtx_borrowMut ℓ_s .hole (F.atCtx C_outer)).trans
        (BorShrFracMap.atCtx_hole _)).symm
    rw [h1, BorShrFracMap.plugCtx_comp, BorShrFracMap.plugCtx_comp,
      BorShrFracMap.atCtx_comp, BorShrFracMap.plugCtx_comp, SymValCtx.comp_assoc]
    rfl
  have hplug_v :
      C_outer.plug (.borrowMut ℓ_s (.slice et (pre ++ C_inner.plug v_hole' :: post))) =
      (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))).plug v_hole' := by
    rw [SymValCtx.plug_comp]; rfl
  irevert Hfr_root'; rw [hplug_f, hplug_v]; iintro Hfr_root'
  iexists (repl_out (.borrowRes ℓ_w))
  iframe Hown_root' Hfr_root'

end UnsizedSliceBorrowFocusing

/-! ## Section 5: Silent Kernel Sanity Canaries (`0` Banned Tokens) -/

section PlaceHoleSanityCanaries

private example := @OwnLocalHole_focus_acc_any
private example := @OwnValNoAddr_hole_acc_any
private example := @OwnAnonPolySlot_borrowMut_extract
private example := @OwnAnonPolySlot_borrowMut_unsized_extract
private example := @OwnPlacedBorrowMutUnsized_deref_acc
private example := @OwnUnsizedSliceBorrow_elem_focus_acc
private example := @HeapAllocPlaceBounds.empty
private example := @HeapAllocPlaceBounds.insert
private example := @SymCtxPlaceTrace_inbounds
private example := @SymCtxOptPlaceTrace_inbounds

end PlaceHoleSanityCanaries

end Aeneas.IrisWP
