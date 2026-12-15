/-
  High-Level `aeneasPolyFnSpec`, `ExternFunCharon`, & Adapter Bridges for Fixed-Size Arrays,
  `split_at{,_mut}`, & `from_raw_parts{,_mut}` (`Aeneas.Stdlib.SliceOpsWP`, Wave-4A `M68c`):
  - **Section 4.1**: Fixed-size arrays `<[T; N]>` (`Index` & `IndexMut`).
  - **Section 4.2**: `<[T]>::split_at` & `<[T]>::split_at_mut`.
  - **Section 4.3**: `core::slice::from_raw_parts{,_mut}` `CrateFnSpecsCharon` adapters.
  - **Section 4.4**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.Stdlib.SliceIndexOpsWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.IrisWP _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 4: Fixed-Size Arrays `<[T; N]>`, `split_at{,_mut}`, `from_raw_parts`, & Canaries -/

/-! ### 4.1 Fixed-Size Arrays `<[T; N]>` (`Index` & `IndexMut`) -/

section ArrayIndexHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem resolveSymHiTyRel?_array_typeVar0 (env : HiTypeEnv T GF Eff pc)
    {H_T : HiTyRel T GF Eff pc} (hres : env.resolve? (.typeVar 0) = some H_T)
    {N : Nat} {elemSz : Size} {elemAl : Align}
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog) :
    env.resolve? (.array (.typeVar 0) N) = some (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr) := by
  dsimp only [HiTypeEnv.resolve?] at hres ⊢
  rw [resolveSymHiTyRel?_array, hres]
  dsimp only
  split
  · next sz' al' hel' =>
    rw [helay] at hel'; injection hel' with h1; injection h1 with hsz hal
    subst hsz; subst hal
    have hwf' : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (N : Int)).Wf T pc.env.prog := hwf_arr
    simp [hwf']
  · next hnot => exfalso; exact hnot elemSz elemAl helay

theorem array_evalHiCarrier_array_adt {krate : Crate} {fd : FunDecl}
    (tyC : Fin fd.generics.numTypes → Type) (cV : Fin fd.generics.numConsts → Int)
    {lay : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyC cV lay) (adtMap : AdtCarrierMap)
    (elem : SymTy) (N : Nat) :
    evalHiCarrier krate fd tyC cV dicts (.array elem N) adtMap =
      List (evalHiCarrier krate fd tyC cV dicts elem adtMap) := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]

theorem symTy_eq_array_typeVar_of_eraseSlotTy_eq_resolve_some
    {env : HiTypeEnv T GF Eff pc} {t : SymTy} {vid : TypeVarId} {N : Nat}
    (her : t.eraseSlotTy = .array (.typeVar vid) N) (hres : (env.resolve? t).isSome = true) :
    t = .array (.typeVar vid) N := by
  cases t with
  | array elem n =>
    obtain ⟨hel_er, hn⟩ : elem.eraseSlotTy = .typeVar vid ∧ n = N := by
      simpa [SymTy.eraseSlotTy] using her
    subst hn
    dsimp only [HiTypeEnv.resolve?] at hres
    rw [resolveSymHiTyRel?_array] at hres
    cases h_el : env.resolve? elem with
    | none => simp [HiTypeEnv.resolve?] at h_el; simp [h_el] at hres
    | some _ =>
      have h_eq := symTy_eq_typeVar_of_eraseSlotTy_eq_resolve_some hel_er h_el
      subst h_eq; rfl
  | ref _ _ _ => simp [HiTypeEnv.resolve?, resolveSymHiTyRel?.eq_def] at hres
  | _ => simp [SymTy.eraseSlotTy] at her

theorem symTy_eq_array_typeVar_of_eraseSlotTy_eq_hasBorrows_false
    {t : SymTy} {vid : TypeVarId} {N : Nat}
    (hb : t.hasBorrows = false)
    (her : t.eraseSlotTy = .array (.typeVar vid) N) :
    t = .array (.typeVar vid) N := by
  cases t with
  | array elem n =>
    simp only [SymTy.hasBorrows] at hb
    obtain ⟨hel_er, hn⟩ : elem.eraseSlotTy = .typeVar vid ∧ n = N := by
      simpa [SymTy.eraseSlotTy] using her
    subst hn
    rw [symTy_eq_typeVar_of_eraseSlotTy_eq_hasBorrows_false hb hel_er]
  | ref _ _ _ => simp [SymTy.hasBorrows] at hb
  | _ => simp [SymTy.eraseSlotTy] at her

theorem arrayHiTyRel_isSized (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog) :
    (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr).semInterp.resolvedTy.pointee.layout.isSized = true := rfl

theorem array_placeInboundsFor_eq (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (p : MrPlace) :
    PlaceInboundsFor (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr) p =
      iprop(⌜SizedPlaceAddrBounds T p ⟨N * elemSz.raw⟩ elemAl⌝ ∗
        live_place_inbounds T p ⟨N * elemSz.raw⟩) := by
  have hlay : (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr).semInterp.resolvedTy.ty.layout? T =
      some (.Sized ⟨N * elemSz.raw⟩ elemAl) := by
    have heq := (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr).semInterp.tyWf.layout_eq
    simpa [arrayHiTyRel, arrayHiTyRelWithSem, arraySemTyInterp, arrayResolvedTy] using heq
  exact PlaceInboundsFor_sized hlay

theorem sizedPlaceAddrBounds_arrayElem (H_T : HiTyRel T GF Eff pc)
    {N i : Nat} {elemSz : Size} {elemAl : Align} {p : MrPlace}
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hb : SizedPlaceAddrBounds T p ⟨N * elemSz.raw⟩ elemAl)
    (hi : i < N) :
    SizedPlaceAddrBounds T (placeOffset p ⟨i * elemSz.raw⟩) elemSz elemAl := by
  have hdvd : elemSz.bytes % elemAl.bytes = 0 :=
    Ty.wf_layout_sized_aligned T pc.env.prog H_T.semInterp.resolvedTy.ty elemSz elemAl
      H_T.semInterp.tyWf.ty_wf helay
  refine hb.sub_place ?_ ?_
  · simp only [Size.bytes, Int.ofNat_eq_natCast, ← Int.natCast_add]
    exact Int.ofNat_le.mpr (by
      have h1 : i * elemSz.raw + elemSz.raw = (i + 1) * elemSz.raw := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [h1]
      exact Nat.mul_le_mul_right elemSz.raw (Nat.succ_le_of_lt hi))
  · exact array_elem_aligned_step hb.2.1 hdvd i

theorem arrayShrHiPlace_val_eq_array (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (xs : { xs : List H_T.HiTy // xs.length = N }) (ws : List H_T.ShrWit) (u : LLBCVal) :
    (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr).shrHiPlace γt q p xs ws u ⊢@{IProp GF}
      ∃ us : List LLBCVal, ⌜u = .array us⌝ ∗
        (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr).shrHiPlace γt q p xs ws (.array us) := by
  cases u with
  | array us =>
    iintro H; iexists us; isplitr; · ipureintro; rfl
    iexact H
  | _ =>
    iunfold HiTyRel.shrHiPlace; dsimp only [arrayHiTyRel, arrayHiTyRelWithSem]
    iintro ⟨%hf, _⟩; exact False.elim hf

theorem arrayOwnHiPlace_val_eq_array (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (γt : LLBCThreadId) (p : MrPlace)
    (xs : { xs : List H_T.HiTy // xs.length = N }) (v : LLBCVal) :
    (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr).ownHiPlace γt p xs v ⊢@{IProp GF}
      ∃ vs : List LLBCVal, ⌜v = .array vs⌝ ∗
        (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr).ownHiPlace γt p xs (.array vs) := by
  cases v with
  | array vs =>
    iintro H; iexists vs; isplitr; · ipureintro; rfl
    iexact H
  | _ =>
    iunfold HiTyRel.ownHiPlace; dsimp only [arrayHiTyRel, arrayHiTyRelWithSem]
    iintro ⟨%hf, _⟩; exact False.elim hf

theorem array_shrHiPlace_congr_H {H₁ : HiTyRel T GF Eff pc} (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (h : H₁ = arrayHiTyRel H_T N elemSz elemAl helay hwf_arr)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : H₁.HiTy) (w : H₁.ShrWit) (u : LLBCVal) :
    let a_arr : { xs : List H_T.HiTy // xs.length = N } := cast (congrArg HiTyRel.HiTy h) a
    let w_arr : List H_T.ShrWit := cast (congrArg HiTyRel.ShrWit h) w
    H₁.shrHiPlace γt q p a w u ⊢@{IProp GF}
      (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr).shrHiPlace γt q p a_arr w_arr u := by
  subst h; exact .rfl

theorem array_shrHiPlace_congr_H_symm {H₁ : HiTyRel T GF Eff pc} (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (h : H₁ = arrayHiTyRel H_T N elemSz elemAl helay hwf_arr)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : H₁.HiTy) (w : H₁.ShrWit) (u : LLBCVal) :
    let a_arr : { xs : List H_T.HiTy // xs.length = N } := cast (congrArg HiTyRel.HiTy h) a
    let w_arr : List H_T.ShrWit := cast (congrArg HiTyRel.ShrWit h) w
    (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr).shrHiPlace γt q p a_arr w_arr u ⊢@{IProp GF}
      H₁.shrHiPlace γt q p a w u := by
  subst h; exact .rfl

theorem ownMutBindPlace_restore_array_typeVar0 {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b : MutPlaceBind T GF Eff pc)
    {H_T : HiTyRel T GF Eff pc} {N : Nat} {elemSz : Size} {elemAl : Align}
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (hres_T : env.resolve? (.typeVar 0) = some H_T)
    (hb_nb : b.innerTy.hasBorrows = false)
    (hb_er : b.innerTy.eraseSlotTy = (SymTy.array (.typeVar 0) N).eraseSlotTy)
    (a_slot : ctx.carrier (.array (.typeVar 0) N))
    (a_hi : { xs : List H_T.HiTy // xs.length = N }) (v_in : LLBCVal)
    (hal : b.place.aligned = true)
    (hrel : bridge.rel (.array (.typeVar 0) N) (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr)
      (resolveSymHiTyRel?_array_typeVar0 env hres_T helay hwf_arr) a_slot a_hi)
    {shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)}
    {mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF}
    {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc} :
    (b.loan ↦addr b.place) ∗
      (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr).ownHiPlace γt b.place a_hi v_in ∗
      PlaceInboundsFor (arrayHiTyRel H_T N elemSz elemAl helay hwf_arr) b.place ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b (.array (.typeVar 0) N) a_slot shrPool mutNestedTicket opaqueSpec := by
  have hb_eq : b.innerTy = .array (.typeVar 0) N :=
    symTy_eq_array_typeVar_of_eraseSlotTy_eq_hasBorrows_false hb_nb
      (by simpa [SymTy.eraseSlotTy] using hb_er)
  rcases b with ⟨b_inner, b_H, b_pl, b_ln, b_ty⟩
  dsimp only at hb_eq hb_er hal ⊢
  subst hb_eq
  have hres_arr := resolveSymHiTyRel?_array_typeVar0 env hres_T helay hwf_arr
  iintro ⟨Haddr, Hown, #Hinb⟩
  unfold OwnMutBindPlace; dsimp only
  split
  · rename_i H_b hres_b
    have hH_eq : H_b = arrayHiTyRel H_T N elemSz elemAl helay hwf_arr := by
      rw [hres_arr] at hres_b; cases hres_b; rfl
    subst hH_eq
    have he : (SymTy.array (.typeVar 0) N).eraseSlotTy = (SymTy.array (.typeVar 0) N).eraseSlotTy := rfl
    rw [dite_eq_left he]
    iexists v_in, a_hi
    isplitr; · ipureintro; exact ⟨hal, by simpa using hrel⟩
    isplitl [Haddr]; · iexact Haddr
    isplitl [Hown]; · iexact Hown
    iexact Hinb
  · rename_i hnone; rw [hres_arr] at hnone; cases hnone

theorem array_elem_sized (H_T : HiTyRel T GF Eff pc) {elemSz : Size} {elemAl : Align}
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl)) :
    H_T.semInterp.resolvedTy.pointee.layout.isSized = true := by
  have hle := H_T.semInterp.tyWf.layout_eq
  cases hpl : H_T.semInterp.resolvedTy.pointee.layout with
  | Sized _ _ => rfl
  | _ => rw [hpl] at hle; rw [helay] at hle; cases hle

theorem array_elem_sz_eq (H_T : HiTyRel T GF Eff pc) {elemSz : Size} {elemAl : Align}
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl)) :
    sliceElemSz H_T (array_elem_sized H_T helay) = elemSz := by
  have h_le := sliceElem_layout H_T (array_elem_sized H_T helay)
  rw [helay] at h_le; injection h_le with h1; injection h1 with hsz _; exact hsz.symm

theorem array_getElem_eq_of_eq {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (he : i = j) : xs[i]'hi = xs[j]'hj := by
  subst he; rfl

end ArrayIndexHelpers

section ArrayIndexSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `<[T; N]>::index(&[T; N], usize) -> &T`. -/
noncomputable def arrayIndexShrLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (N : Nat) (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (q : Qp) (p_arr : MrPlace)
    (xs : { xs : List H_T.HiTy // xs.length = N }) (ws : List H_T.ShrWit) (us : List LLBCVal)
    (idx : Usize64) (Ψ : H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args :=
    let H_arr := arrayHiTyRel H_T N elemSz elemAl helay hwf_arr
    let refShrArrTy := Ty.Ptr (.Ref .Immutable H_arr.semInterp.resolvedTy.pointee)
    iprop(
      ⌜args = [(.Ptr p_arr.ptr, refShrArrTy), (.Int idx.val, .Int (IntType.usizeTy T))] ∧
        SizedPlaceAddrBounds T p_arr ⟨N * elemSz.raw⟩ elemAl ∧
        p_arr.ptr.metadata = none ∧ p_arr.aligned = true⌝ ∗
      NaPool γt (↑unsyncN) ∗
      H_arr.shrHiPlace γt q p_arr xs ws (.array us) ∗
      live_place_inbounds T p_arr ⟨N * elemSz.raw⟩ ∗
      wpWith (MSpecs γt) ⊤ TermPost (slice_index_shr_itree xs.1 idx) Ψ)
  Post γt rv :=
    let H_arr := arrayHiTyRel H_T N elemSz elemAl helay hwf_arr
    let p_elem := placeOffset p_arr ⟨idx.toNat * elemSz.raw⟩
    iprop(
      ∃ (hix : idx.toNat < xs.1.length) (hiw : idx.toNat < ws.length) (hiu : idx.toNat < us.length),
        ⌜rv = .Ptr p_elem.ptr⌝ ∗
        NaPool γt (↑unsyncN) ∗
        H_T.shrHiPlace γt q p_elem (xs.1[idx.toNat]'hix) (ws[idx.toNat]'hiw) (us[idx.toNat]'hiu) ∗
        live_place_inbounds T p_elem elemSz ∗
        (H_T.shrHiPlace γt q p_elem (xs.1[idx.toNat]'hix) (ws[idx.toNat]'hiw) (us[idx.toNat]'hiu) -∗
          H_arr.shrHiPlace γt q p_arr xs ws (.array us)) ∗
        Ψ (xs.1[idx.toNat]'hix))

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `<[T; N]>::index_mut(&mut [T; N], usize) -> &mut T`. -/
noncomputable def arrayIndexMutLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (N : Nat) (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (p_arr : MrPlace) (xs : { xs : List H_T.HiTy // xs.length = N }) (vs : List LLBCVal)
    (idx : Usize64)
    (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF) :
    LFnSpec GF where
  Pre γt args :=
    let H_arr := arrayHiTyRel H_T N elemSz elemAl helay hwf_arr
    let refMutArrTy := Ty.Ptr (.Ref .Mutable H_arr.semInterp.resolvedTy.pointee)
    iprop(
      ⌜args = [(.Ptr p_arr.ptr, refMutArrTy), (.Int idx.val, .Int (IntType.usizeTy T))] ∧
        SizedPlaceAddrBounds T p_arr ⟨N * elemSz.raw⟩ elemAl ∧
        p_arr.ptr.metadata = none ∧ p_arr.aligned = true⌝ ∗
      NaPool γt (↑unsyncN) ∗
      H_arr.ownHiPlace γt p_arr xs (.array vs) ∗
      live_place_inbounds T p_arr ⟨N * elemSz.raw⟩ ∗
      wpWith (MSpecs γt) ⊤ TermPost (slice_index_mut_itree xs.1 idx) Ψ)
  Post γt rv :=
    let H_arr := arrayHiTyRel H_T N elemSz elemAl helay hwf_arr
    let p_elem := placeOffset p_arr ⟨idx.toNat * elemSz.raw⟩
    iprop(
      ∃ (hix : idx.toNat < xs.1.length) (v_i : LLBCVal),
        ⌜rv = .Ptr p_elem.ptr⌝ ∗
        NaPool γt (↑unsyncN) ∗
        H_T.ownHiPlace γt p_elem (xs.1[idx.toNat]'hix) v_i ∗
        live_place_inbounds T p_elem elemSz ∗
        (∀ (a' : H_T.HiTy) (v' : LLBCVal),
          H_T.ownHiPlace γt p_elem a' v' -∗
          ∃ vs' : List LLBCVal,
            H_arr.ownHiPlace γt p_arr ⟨xs.1.set idx.toNat a', by simp [xs.2]⟩ (.array vs')) ∗
        Ψ (xs.1[idx.toNat]'hix, fun a' => pure (xs.1.set idx.toNat a')))

/-- Symbolic signature for `<[T; N]>::index<'a>(&'a [T; N], usize) -> &'a T`. -/
def arrayIndexShrSig (N : Nat) : SymFunSig where
  regions  := [.free 0]
  inputs   := [.ref (.free 0) (.array (.typeVar 0) N) .Shared, .scalar (.Integer (.Unsigned .Usize))]
  output   := .ref (.free 0) (.typeVar 0) .Shared
  outlives := []

theorem arrayIndexShrSig_hasNonStaticMut (N : Nat) :
    (arrayIndexShrSig N).hasNonStaticMutSignature = false := by
  unfold SymFunSig.hasNonStaticMutSignature SymFunSig.activeRegions
  simp [arrayIndexShrSig, SymTy.hasMutBorrowIn.eq_def]

/-- Layer-1 polymorphic `ITree` model for `<[T; N]>::index(&[T; N], usize) -> &T`. -/
noncomputable def arrayIndexShrPolyITreeModel {krate : Crate} (fd : FunDecl)
    (adtMap : AdtCarrierMap) (aliasFuel : Nat)
    (N : Nat) (hnt : 0 < fd.generics.numTypes)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = arrayIndexShrSig N) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals _ dicts a_args =>
    let pair : List (tyCarriers ⟨0, hnt⟩) × Usize64 :=
      cast (by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [arrayIndexShrSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, array_evalHiCarrier_array_adt,
          mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt,
          slice_evalHiCarrier_usize_adt]) a_args
    cast (by
      dsimp only [ReturnAndBackTuple]; rw [hinf]; dsimp only
      rw [hsig, arrayIndexShrSig_hasNonStaticMut]
      simp only [Bool.false_eq_true, ↓reduceIte, arrayIndexShrSig]
      rw [mem_evalHiCarrier_ref_adt,
        mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt])
      (slice_index_shr_itree (Eff := Eff) pair.1 pair.2)

/-- Symbolic signature for `<[T; N]>::index_mut<'a>(&'a mut [T; N], usize) -> &'a mut T`. -/
def arrayIndexMutSig (N : Nat) : SymFunSig where
  regions  := [.free 0]
  inputs   := [.ref (.free 0) (.array (.typeVar 0) N) .Mut, .scalar (.Integer (.Unsigned .Usize))]
  output   := .ref (.free 0) (.typeVar 0) .Mut
  outlives := []

theorem arrayIndexMutSig_hasNonStaticMut (N : Nat) :
    (arrayIndexMutSig N).hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature arrayIndexMutSig
  simp only [SymFunSig.activeRegions, List.any_cons, List.any_nil, Bool.or_false]
  rw [SymTy.hasMutBorrowIn.eq_def]; simp

theorem arrayIndexMutSig_nestedInnerRegions (N : Nat) :
    (arrayIndexMutSig N).nestedInnerRegions = [] := by
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [show (arrayIndexMutSig N).activeRegions = [.free 0] from rfl]
  simp only [List.filter_cons, List.filter_nil, arrayIndexMutSig, List.flatMap_cons, List.flatMap_nil]
  rw [SymTy.collectNestedOuterRegions.eq_def, SymTy.collectNestedOuterRegions.eq_def]
  simp only [List.append_nil]
  rw [SymTy.collectNestedOuterRegions.eq_def]
  simp [SymTy.collectNestedOuterRegions.eq_def]

theorem arrayIndexMut_outlivesDagOrder (N : Nat) :
    (inferSigSlots (arrayIndexMutSig N)).outlivesDagOrder = [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]
  rw [show (arrayIndexMutSig N).activeRegions = [.free 0] from rfl]
  rw [show outlivesChildrenFor (arrayIndexMutSig N) = fun _ => [] from by
    funext r; unfold outlivesChildrenFor arrayIndexMutSig; rfl]
  rfl

theorem arrayIndexMut_mainInSlotTys (N : Nat) :
    mainInSlotTysAt (inferSigSlots (arrayIndexMutSig N)) (.free 0) = [.typeVar 0] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots (arrayIndexMutSig N)).sig = arrayIndexMutSig N from rfl]
  rw [show (arrayIndexMutSig N).nestedInnerRegions = [] from arrayIndexMutSig_nestedInnerRegions N]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, arrayIndexMutSig]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp only [beq_self_eq_true, ↓reduceIte, SymTy.eraseSlotTy.eq_def]
  rw [SymTy.projMutSlotTysAt.eq_def]; simp

theorem arrayIndexMut_mainOutSlotTys (N : Nat) :
    mainOutSlotTysAt (inferSigSlots (arrayIndexMutSig N)) (.free 0) = [.array (.typeVar 0) N] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots (arrayIndexMutSig N)).sig = arrayIndexMutSig N from rfl]
  rw [show (arrayIndexMutSig N).nestedInnerRegions = [] from arrayIndexMutSig_nestedInnerRegions N]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
    List.append_nil, arrayIndexMutSig, List.flatMap_cons]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp only [beq_self_eq_true, ↓reduceIte, SymTy.eraseSlotTy.eq_def]
  rw [SymTy.directMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]
  simp

/-- Layer-1 polymorphic `ITree` model for `<[T; N]>::index_mut(&mut [T; N], usize) -> &mut T`. -/
noncomputable def arrayIndexMutPolyITreeModel {krate : Crate} (fd : FunDecl)
    (adtMap : AdtCarrierMap) (aliasFuel : Nat)
    (N : Nat) (hnt : 0 < fd.generics.numTypes)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = arrayIndexMutSig N) (hinfo_eq : info = inferSigSlots info.sig) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals _ dicts a_args =>
    let pair : List (tyCarriers ⟨0, hnt⟩) × Usize64 :=
      cast (by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [arrayIndexMutSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, array_evalHiCarrier_array_adt,
          mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt,
          slice_evalHiCarrier_usize_adt]) a_args
    cast (by
      simp only [ReturnAndBackTuple, hinf]
      rw [hinfo_eq, hsig]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if (arrayIndexMutSig N).hasNonStaticMutSignature then
            evalHiCarrier krate fd tyCarriers constVals dicts (arrayIndexMutSig N).output adtMap ×
            BackClosureTuple Eff krate fd tyCarriers constVals dicts (inferSigSlots (arrayIndexMutSig N)) adtMap
          else evalHiCarrier krate fd tyCarriers constVals dicts (arrayIndexMutSig N).output adtMap)
      rw [arrayIndexMutSig_hasNonStaticMut]
      dsimp only [↓reduceIte, BackClosureTuple]
      rw [arrayIndexMut_outlivesDagOrder]
      dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots (arrayIndexMutSig N)).sig.nestedInnerRegions = [] from
        arrayIndexMutSig_nestedInnerRegions N]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [arrayIndexMut_mainInSlotTys, arrayIndexMut_mainOutSlotTys]
      simp [arrayIndexMutSig, rightProdType,
        mem_evalHiCarrier_ref_adt, array_evalHiCarrier_array_adt,
        mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt])
      (slice_index_mut_itree (Eff := Eff) pair.1 pair.2)

/-- Lift `arrayIndexShrLFnSpec` into `OwnStateSpecs.aeneasPolyFnSpec` (`<T>::index` on `[T; N]`). -/
theorem arrayIndexShr_aeneasPolyFnSpec_of_core
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (N : Nat) (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = arrayIndexShrSig N) (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    {elemSz : Size} {elemAl : Align}
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function) (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (q : Qp) (p_arr : MrPlace) (xs : { xs : List H_T.HiTy // xs.length = N })
        (ws : List H_T.ShrWit) (us : List LLBCVal) (idx : Usize64) (Ψ : H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func (arrayIndexShrLFnSpec MSpecs TermPost H_T N elemSz elemAl helay hwf_arr q p_arr xs ws us idx Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (arrayIndexShrPolyITreeModel fd adtMap aliasFuel N hnt info hinf hsig) binds hadt opaqueSpec) := by
  have hnoMut : info.sig.hasNonStaticMutSignature = false := by rw [hsig]; exact arrayIndexShrSig_hasNonStaticMut N
  have hsigIn : info.sig.inputs = [.ref (.free 0) (.array (.typeVar 0) N) .Shared, .scalar (.Integer (.Unsigned .Usize))] := by
    rw [hsig]; rfl
  have hsigOut : info.sig.output = .ref (.free 0) (.typeVar 0) .Shared := by rw [hsig]; rfl
  have hact : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  let H_arr := arrayHiTyRel H_T N elemSz elemAl helay hwf_arr
  have hres_arr : hvalid.env.resolve? (.array (.typeVar 0) N) = some H_arr :=
    resolveSymHiTyRel?_array_typeVar0 hvalid.env hres_T helay hwf_arr
  have hb_arr : (SymTy.array (.typeVar 0) N).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTy.hasBorrows.eq_def]
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hsz_u := sliceUsize_validSize pc
  have hal_u := sliceUsize_align? hptr8
  have hres_u := resolveSymHiTyRel?_usize hptr8 hvalid.env
  have hb_u : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_2 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref (.free 0) (.array (.typeVar 0) N) .Shared) (.scalar (.Integer (.Unsigned .Usize))) hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %mv1, %ty1, %hargs_eq, %hpop_ok, Hhd, Htl⟩
  subst hargs_eq
  cases hpop : popCallShrBind binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (slice_ownCallValCore_ref_shr_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.array (.typeVar 0) N) _ mv0 ty0 binds.toCursor cur₁ hb_arr hpop) $$ Hhd with %hf
      exact False.elim hf
    | some b =>
      icases (slice_ownCallValCore_ref_shr_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.array (.typeVar 0) N) _ mv0 ty0 binds.toCursor cur₁ b hb_arr hpop hres_arr) $$ Hhd with
        ⟨%hH, %⟨hmv0, hty0, hal_b, _, hrel_arr⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
      subst hmv0; subst hty0
      have hstep1 :
          popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) (.array (.typeVar 0) N) .Shared)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) (.array (.typeVar 0) N) .Shared) ×
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).1 binds.toCursor = (true, cur₁) := by
        rw [popCallValBindsVal_ref_shr_borrowFree _ _ _ _ _ _ _ _ hb_arr, hpop]; rfl
      obtain ⟨hshr_eq, hcomp_eq⟩ := slice_popCallShrBind_2arg_eq binds hstep1 hpop hpop_ok
      irevert Htl; rw [hstep1, mem_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ _ _ hb_u]; iintro Htl
      icases (mem_ownBorrowFreeArg_elim hvalid.env hvalid.ctx hvalid.bridge γt
          (.scalar (.Integer (.Unsigned .Usize))) _ mv1 ty1 hres_u) $$ Htl with
        ⟨%idx_raw, %⟨hty1, hrel_idx⟩, Hown_idx⟩
      subst hty1
      icases (uScalarHiTyRel_usize_hiOwnVal_iff (sliceUsizeAl T) hsz_u hal_u γt idx_raw mv1).mp $$ Hown_idx with ⟨%hmv1, _⟩
      subst hmv1
      let a_hi_arr : { xs : List H_T.HiTy // xs.length = N } := cast (congrArg HiTyRel.HiTy hH) b.a_hi
      let w_arr : List H_T.ShrWit := cast (congrArg HiTyRel.ShrWit hH) b.w
      icases (array_shrHiPlace_congr_H H_T N elemSz elemAl helay hwf_arr hH γt b.q b.place b.a_hi b.w b.u) $$
        Hshr_b with Hshr_b'
      icases (arrayShrHiPlace_val_eq_array H_T N elemSz elemAl helay hwf_arr γt b.q b.place a_hi_arr w_arr b.u) $$
        Hshr_b' with ⟨%us_b, %hu_b, Hshr_b'⟩
      have hinb_conv : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF}
          ⌜SizedPlaceAddrBounds T b.place ⟨N * elemSz.raw⟩ elemAl⌝ ∗
          live_place_inbounds T b.place ⟨N * elemSz.raw⟩ := by
        rw [hH, array_placeInboundsFor_eq]
      icases hinb_conv $$ Hinb_b with ⟨%hb_arr_bounds, #Hinb_sz⟩
      have h_adt_pair :
          ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64) := by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [arrayIndexShrSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, array_evalHiCarrier_array_adt,
          mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt,
          slice_evalHiCarrier_usize_adt]
      let pair_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64 :=
        cast h_adt_pair (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      obtain ⟨h_p1_eq, hidx_eq⟩ := slice_pair_cast_unpack hvalid hinf hnt hadt (.array (.typeVar 0) N) .Shared hsigIn
        (by rw [array_evalHiCarrier_array_adt, mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt])
        (by rw [hvalid.ctx.carrier_array]) hsz_u hal_u hres_u binds idx_raw hrel_idx h_adt_pair
      have hrel_arr' : hvalid.bridge.rel (.array (.typeVar 0) N) H_arr hres_arr
          (cast (hvalid.ctx.carrier_ref (.free 0) (.array (.typeVar 0) N) .Shared)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) (.array (.typeVar 0) N) .Shared) ×
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).1) a_hi_arr := by
        have h_rec_heq : ∀ {H₁ H₂ : HiTyRel T GF Eff pc} (h : H₁ = H₂) (a : H₁.HiTy),
            HEq (h ▸ a) a := fun h a => by subst h; rfl
        have h_eq : @Eq H_arr.HiTy (hH ▸ b.a_hi) a_hi_arr :=
          eq_of_heq ((h_rec_heq hH b.a_hi).trans (cast_heq _ _).symm)
        exact (congrArg (hvalid.bridge.rel _ _ hres_arr _) h_eq).mp hrel_arr
      have hrel_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T)
          (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1) a_hi_arr.1 := by
        rw [h_p1_eq]
        exact (hvalid.bridge.rel_array (.typeVar 0) N H_T elemSz elemAl helay hwf_arr hres_T hres_arr _ _).mp hrel_arr'
      obtain ⟨hlen_l1, hrel_get⟩ := list_forall2_cast_left _ (mem_carrier_typeVar hvalid.ctx hnt).symm
        pair_l1.1 a_hi_arr.1 hrel_f2
      let idx64 : Usize64 := cast (congrArg (fun k => UScalar k .Usize) hvalid.bridge.hptr64) idx_raw
      rcases hargs_fn with ⟨a0, a1, hfloc_eq⟩
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      rcases arg_ptrs with _ | ⟨ap0, _ | ⟨ap1, _ | _⟩⟩ <;> simp at hlen_ap
      have h_arr_mk : (H_arr.semInterp.resolvedTy.pointee).layout.metaKind = .None := rfl
      irevert Hargs; rw [hfloc_eq]; iintro Hargs
      iapply threadWP_fupd
      icases (extract_ptr_meta_nz_of_frame_args2_fst .Immutable H_arr.semInterp.resolvedTy.pointee h_arr_mk
          callee_fr a0 a1 ap0 ap1 b.place
          ((Value.Int idx_raw.val : MrValue),
            (uScalarHiTyRel (GF := GF) (Eff := Eff) pc .Usize (sliceUsizeAl T) hsz_u hal_u).semInterp.resolvedTy.ty)) $$
          Hargs with ⟨%⟨hmeta_b, _⟩, Hargs⟩
      irevert Hargs; rw [slice_arg_eq_mr_usize hvalid.bridge.hptr64 idx_raw, ← hfloc_eq]; iintro Hargs
      by_cases hix : idx64.toNat < a_hi_arr.1.length
      · have hix_l1 : pair_l1.2.toNat < pair_l1.1.length := by rw [← hidx_eq, hlen_l1]; exact hix
        let a_out0 : hvalid.ctx.carrier info.sig.output :=
          cast (by
            rw [hsigOut]
            exact (mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt).symm.trans
              ((mem_evalHiCarrier_ref_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap (.free 0) (.typeVar 0) .Shared).symm.trans
                (congrFun (mem_carrier_adtMap_eq hvalid hadt) (.ref (.free 0) (.typeVar 0) .Shared))))
            (pair_l1.1[pair_l1.2.toNat]'hix_l1)
        let res_val :
            (if info.sig.hasNonStaticMutSignature then
              hvalid.ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
            else hvalid.ctx.carrier info.sig.output) := cast (by simp [hnoMut]) a_out0
        have hit_eq :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (arrayIndexShrPolyITreeModel fd adtMap aliasFuel N hnt info hinf hsig
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) = pure res_val := by
          unfold arrayIndexShrPolyITreeModel slice_index_shr_itree
          dsimp only; rw [dite_eq_left hix_l1, cast_cast]
          have h_cast_it : ∀ {A B : Type}
              (hIT : _root_.ITree.ITree (termE ⊕ₑ Eff) A = _root_.ITree.ITree (termE ⊕ₑ Eff) B)
              (hAB : A = B) (x : A) (y : B), HEq x y → cast hIT (Pure.pure x) = Pure.pure y := by
            intro A B hIT hAB x y he; subst hAB; cases he; rfl
          have h_ty_it :
              hvalid.ctx.tyCarriers ⟨0, hnt⟩ =
              (if info.sig.hasNonStaticMutSignature then
                hvalid.ctx.carrier info.sig.output ×
                BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
              else hvalid.ctx.carrier info.sig.output) := by
            rw [hnoMut, hsigOut]
            exact (mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt).symm.trans
              ((mem_evalHiCarrier_ref_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap (.free 0) (.typeVar 0) .Shared).symm.trans
                (congrFun (mem_carrier_adtMap_eq hvalid hadt) (.ref (.free 0) (.typeVar 0) .Shared)))
          refine h_cast_it _ h_ty_it _ res_val ?_
          have h_eq_pl :
              (cast _ (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
                List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64) = pair_l1 := rfl
          have h_eq_el :
              ((cast _ (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
                List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64).1[
                  (cast _ (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
                    List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64).2.toNat]'(by simpa only [h_eq_pl] using hix_l1)) =
              pair_l1.1[pair_l1.2.toNat]'hix_l1 := rfl
          dsimp only [res_val, a_out0]
          exact (heq_of_eq h_eq_el).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
        irevert Hwp; dsimp only; rw [hit_eq, wpWith_pure]; iintro Hwp
        imod Hwp with Hψ; imodintro
        ihave Hix_wp := Hcore $$ %b.q %b.place %a_hi_arr %w_arr %us_b %idx64
          %(fun x_el => iprop(⌜x_el = a_hi_arr.1[idx64.toNat]'hix⌝ ∗ binds.Ψ res_val))
        iapply Hix_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([ap0, ap1])
          %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable H_arr.semInterp.resolvedTy.pointee)),
             (.Int idx64.val, .Int (IntType.usizeTy T))])
          %callee_ret_ty [] [Hshr_b' Hpool_u Hψ Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · unfold arrayIndexShrLFnSpec
            isplitr; · ipureintro; exact ⟨rfl, hb_arr_bounds, hmeta_b, hal_b⟩
            isplitl [Hpool_u]; · iexact Hpool_u
            isplitl [Hshr_b']; · iexact Hshr_b'
            isplitr; · iexact Hinb_sz
            rw [slice_index_shr_itree_eq_pure a_hi_arr.1 idx64 hix, wpWith_pure]
            imodintro; isplitr; · ipureintro; rfl
            iexact Hψ
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
          iunfold arrayIndexShrLFnSpec at Hpost
          icases Hpost with ⟨%hix', %hiw', %hiu', %hrv, Hpool_u', Hshr_el, #Hinb_el, Hwand, %hx_eq, Hψ⟩
          iapply threadWP_fupd
          let p_elem := placeOffset b.place ⟨idx64.toNat * elemSz.raw⟩
          imod (loanAddrTok_alloc p_elem) with ⟨%ℓ_ret, #Haddr_ret⟩
          imodintro
          let b_ret : ShrPlaceBind T GF Eff pc :=
            { innerTy := .typeVar 0, H_in := H_T, place := p_elem, loan := ℓ_ret,
              q := b.q, a_hi := a_hi_arr.1[idx64.toNat]'hix,
              w := w_arr[idx64.toNat]'hiw', u := us_b[idx64.toNat]'hiu' }
          let retCur : CallBindCursor T GF Eff pc := { shrBinds := fun r => if r == .free 0 then [b_ret] else [] }
          iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hshr_el Hwand Hpool'] Hpts
          · ipureintro; exact hjmp
          · isplitr [Hpool']
            · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
              iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
              isplitl [Hψ]; · iexact Hψ
              isplitl [Hpool_u']; · iexact Hpool_u'
              dsimp only [res_val]
              rw [slice_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ _ _ hnoMut]
              isplitl [Hshr_el]
              · have h_rel_el : hvalid.bridge.rel (.typeVar 0) H_T hres_T
                    (cast (hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Shared) (cast (by rw [hsigOut]) a_out0))
                    (a_hi_arr.1[idx64.toNat]'hix) := by
                  have h_eq_car :
                      cast (hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Shared) (cast (by rw [hsigOut]) a_out0) =
                      cast (mem_carrier_typeVar hvalid.ctx hnt).symm (pair_l1.1[pair_l1.2.toNat]'hix_l1) := by
                    apply eq_of_heq; dsimp only [a_out0]
                    exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
                  rw [h_eq_car]
                  have h_idx_get : a_hi_arr.1[idx64.toNat]'hix = a_hi_arr.1[pair_l1.2.toNat]'(hidx_eq ▸ hix) :=
                    array_getElem_eq_of_eq a_hi_arr.1 hix (hidx_eq ▸ hix) (congrArg UScalar.toNat hidx_eq)
                  rw [h_idx_get]; exact hrel_get pair_l1.2.toNat hix_l1 (hidx_eq ▸ hix)
                have hal_el : b_ret.place.aligned = true := by dsimp only [b_ret, p_elem, placeOffset]; exact hal_b
                iapply (slice_ownCallRet_ref_inner_shr_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt info _ rv (.free 0) (.typeVar 0) b_ret H_T hb_tv hres_T hsigOut rfl rfl ⟨hrv, hal_el, h_rel_el⟩)
                isplitr; · iexact Haddr_ret
                isplitl [Hshr_el]; · rw [← hx_eq]; iexact Hshr_el
                · rw [PlaceInboundsFor_sized helay]
                  isplitr
                  · ipureintro
                    exact sizedPlaceAddrBounds_arrayElem H_T helay hb_arr_bounds (a_hi_arr.2 ▸ hix)
                  · iexact Hinb_el
              · iapply (ShrReturnWands_of_noCompound binds retCur γt (by
                  intro ρ hρ; rw [hact, List.mem_singleton] at hρ; subst hρ; exact hcomp_eq))
                rw [hact]
                iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                iintro Hlist
                have hlist_ret : retCur.shrBinds (.free 0) = [b_ret] := by simp [retCur]
                rw [hlist_ret, hshr_eq]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).mp $$ Hlist with ⟨_, Hshr_ret⟩
                isplitr; · iexact Haddr_b
                have hshr_back_conv :
                    H_arr.shrHiPlace γt b.q b.place a_hi_arr w_arr (.array us_b) ⊢@{IProp GF}
                      b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
                  rw [hu_b]
                  exact array_shrHiPlace_congr_H_symm H_T N elemSz elemAl helay hwf_arr hH γt b.q b.place b.a_hi b.w (.array us_b)
                iapply hshr_back_conv; iapply Hwand
                dsimp only [b_ret]; rw [hx_eq]; iexact Hshr_ret
            · iexact Hpool'
      · have hix_l1 : ¬ (pair_l1.2.toNat < pair_l1.1.length) := by rw [← hidx_eq, hlen_l1]; exact hix
        have hit_ab :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (arrayIndexShrPolyITreeModel fd adtMap aliasFuel N hnt info hinf hsig
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) = TermE.term .Abort := by
          unfold arrayIndexShrPolyITreeModel slice_index_shr_itree
          dsimp only; rw [dite_eq_right hix_l1, cast_cast]
          have h_cast_ab : ∀ {A B : Type}
              (hIT : _root_.ITree.ITree (termE ⊕ₑ Eff) A = _root_.ITree.ITree (termE ⊕ₑ Eff) B)
              (hAB : A = B), cast hIT (TermE.term .Abort) = TermE.term .Abort := fun hIT hAB => by subst hAB; rfl
          have h_ty_it : hvalid.ctx.tyCarriers ⟨0, hnt⟩ =
              (if info.sig.hasNonStaticMutSignature then
                hvalid.ctx.carrier info.sig.output ×
                BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
              else hvalid.ctx.carrier info.sig.output) := by
            rw [hnoMut, hsigOut]
            exact (mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt).symm.trans
              ((mem_evalHiCarrier_ref_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap (.free 0) (.typeVar 0) .Shared).symm.trans
                (congrFun (mem_carrier_adtMap_eq hvalid hadt) (.ref (.free 0) (.typeVar 0) .Shared)))
          exact h_cast_ab _ h_ty_it
        irevert Hwp; dsimp only; rw [hit_ab, wpWith_term_eq]; iintro Hterm
        imod Hterm with Hterm; imodintro
        have Hwp_ab_lem : TermPost .Abort ⊢@{IProp GF}
            wpWith (MSpecs γt) ⊤ TermPost (slice_index_shr_itree (Eff := Eff) a_hi_arr.1 idx64) (fun _ => iprop(⌜False⌝)) := by
          rw [slice_index_shr_itree_eq_abort a_hi_arr.1 idx64 (Nat.le_of_not_lt hix), wpWith_term_eq]
          iintro Ht; imodintro; iexact Ht
        ihave Hwp_ab := Hwp_ab_lem $$ Hterm
        ihave Hix_wp := Hcore $$ %b.q %b.place %a_hi_arr %w_arr %us_b %idx64 %(fun _ => iprop(⌜False⌝))
        iapply Hix_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([ap0, ap1])
          %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable H_arr.semInterp.resolvedTy.pointee)),
             (.Int idx64.val, .Int (IntType.usizeTy T))])
          %callee_ret_ty [] [Hshr_b' Hpool_u Hwp_ab Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · unfold arrayIndexShrLFnSpec
            isplitr; · ipureintro; exact ⟨rfl, hb_arr_bounds, hmeta_b, hal_b⟩
            isplitl [Hpool_u]; · iexact Hpool_u
            isplitl [Hshr_b']; · iexact Hshr_b'
            isplitr; · iexact Hinb_sz
            iexact Hwp_ab
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, _⟩ _
          irevert Hpost; dsimp only [arrayIndexShrLFnSpec]
          iintro ⟨%_, %_, %_, %_, _, _, _, _, Hfalse⟩
          iexfalso; iexact Hfalse

/-- Canonical `ExternFunCharon` builder for `<[T; N]>::index`. -/
noncomputable def mkArrayIndexShrExternFunCharon
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat) (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel)
    (N : Nat) (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = arrayIndexShrSig N) (hnt : 0 < fd.generics.numTypes)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (fnName : FnName) (mfn : MiniRust.Function)
          (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
          (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
          (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
          (q : Qp) (p_arr : MrPlace) (xs : { xs : List H_T.HiTy // xs.length = N })
          (ws : List H_T.ShrWit) (us : List LLBCVal) (idx : Usize64) (Ψ : H_T.HiTy → IProp GF),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T⌝ -∗
          lfn_wp pc TermPost mfn
            (arrayIndexShrLFnSpec MSpecs TermPost H_T N elemSz elemAl helay hwf_arr q p_arr xs ws us idx Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (_hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        ∃ (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align),
          H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl) ∧
          (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog ∧
          ∃ (a0 a1 : LocalName), hvalid.env.resolve? (.typeVar 0) = some H_T ∧ mfn.args = [a0, a1]) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel := arrayIndexShrPolyITreeModel fd adtMap aliasFuel N hnt info hinf hsig
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_T, elemSz, elemAl, _helay, _hwf_arr, a0, a1, hres_T, hargs_fn⟩ :=
      hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (arrayIndexShr_aeneasPolyFnSpec_of_core hptr8 MSpecs TermPost hvalid N info hinf hsig hnt hadt
      hres_T _helay _hwf_arr binds mfn ⟨a0, a1, hargs_fn⟩ fnEnv.opaqueSpec)
    iintro %q %p_arr %xs %ws %us %idx %Ψ
    ihave Hc := hCore $$ [Hsglob Hspecs]
    · isplitr; · iexact Hsglob
      iexact Hspecs
    iapply Hc $$ %hvalid %hinst %fnName %mfn %H_T %elemSz %elemAl %_helay %_hwf_arr %q %p_arr %xs %ws %us %idx %Ψ []
    ipureintro; exact ⟨hkey, hfn, hres_T⟩

/-- Lift `arrayIndexMutLFnSpec` into `OwnStateSpecs.aeneasPolyFnSpec` (`<[T; N]>::index_mut`). -/
theorem arrayIndexMut_aeneasPolyFnSpec_of_core
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (N : Nat) (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = arrayIndexMutSig N) (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes) (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    {elemSz : Size} {elemAl : Align}
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function) (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_arr : MrPlace) (xs : { xs : List H_T.HiTy // xs.length = N }) (vs : List LLBCVal) (idx : Usize64)
        (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF),
      lfn_wp pc TermPost func (arrayIndexMutLFnSpec MSpecs TermPost H_T N elemSz elemAl helay hwf_arr p_arr xs vs idx Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (arrayIndexMutPolyITreeModel fd adtMap aliasFuel N hnt info hinf hsig hinfo_eq)
          binds hadt opaqueSpec) := by
  have hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true := array_elem_sized H_T helay
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by rw [hsig]; exact arrayIndexMutSig_hasNonStaticMut N
  have hact : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by rw [hinfo_eq, hsig]; exact arrayIndexMut_outlivesDagOrder N
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]; change (arrayIndexMutSig N).nestedInnerRegions.contains (.free 0) = false
    rw [arrayIndexMutSig_nestedInnerRegions N]; rfl
  have hsigIn : info.sig.inputs = [.ref (.free 0) (.array (.typeVar 0) N) .Mut, .scalar (.Integer (.Unsigned .Usize))] := by
    rw [hsig]; rfl
  have hsigOut : info.sig.output = .ref (.free 0) (.typeVar 0) .Mut := by rw [hsig]; rfl
  let H_arr := arrayHiTyRel H_T N elemSz elemAl helay hwf_arr
  have hres_arr : hvalid.env.resolve? (.array (.typeVar 0) N) = some H_arr :=
    resolveSymHiTyRel?_array_typeVar0 hvalid.env hres_T helay hwf_arr
  have hb_arr : (SymTy.array (.typeVar 0) N).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTy.hasBorrows.eq_def]
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  have hsz_u := sliceUsize_validSize pc
  have hal_u := sliceUsize_align? hptr8
  have hres_u := resolveSymHiTyRel?_usize hptr8 hvalid.env
  have hb_u : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_2 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref (.free 0) (.array (.typeVar 0) N) .Mut) (.scalar (.Integer (.Unsigned .Usize))) hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %mv1, %ty1, %hargs_eq, %hpop_ok, Hhd, Htl⟩
  subst hargs_eq
  cases hpop : popCallMutBind false binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (mem_ownCallValCore_ref_mut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.array (.typeVar 0) N) _ mv0 ty0 binds.toCursor cur₁ hne0 hb_arr hpop) $$ Hhd with %hf
      exact False.elim hf
    | some b =>
      icases (mem_ownCallValCore_ref_mut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.array (.typeVar 0) N) _ mv0 ty0 binds.toCursor cur₁ b hne0 hb_arr hpop hres_arr) $$ Hhd with
        ⟨%v_b, %a_hi_arr, %⟨hmv0, hty0, hal_b, her_b, hb_nb, hH, hrel_arr⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv0; subst hty0
      have hstep1 :
          popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) (.array (.typeVar 0) N) .Mut)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) (.array (.typeVar 0) N) .Mut) ×
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).1 binds.toCursor = (true, cur₁) := by
        rw [popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne0 hb_arr, hpop]
      obtain ⟨hmut_eq, hnest_eq, hshr_eq, hcomp_eq, hproj_eq, hnest_proj_eq⟩ :=
        slice_popCallMutBind_2arg_eq binds hstep1 hpop hpop_ok
      irevert Htl; rw [hstep1, mem_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ _ _ hb_u]; iintro Htl
      icases (mem_ownBorrowFreeArg_elim hvalid.env hvalid.ctx hvalid.bridge γt
          (.scalar (.Integer (.Unsigned .Usize))) _ mv1 ty1 hres_u) $$ Htl with
        ⟨%idx_raw, %⟨hty1, hrel_idx⟩, Hown_idx⟩
      subst hty1
      icases (uScalarHiTyRel_usize_hiOwnVal_iff (sliceUsizeAl T) hsz_u hal_u γt idx_raw mv1).mp $$ Hown_idx with ⟨%hmv1, _⟩
      subst hmv1
      let a_hi_sub : { xs : List H_T.HiTy // xs.length = N } := a_hi_arr
      icases (arrayOwnHiPlace_val_eq_array H_T N elemSz elemAl helay hwf_arr γt b.place a_hi_sub v_b) $$
        Hown_b with ⟨%vs_b, %hv_b, Hown_b'⟩
      have hinb_conv : PlaceInboundsFor H_arr b.place ⊢@{IProp GF}
          ⌜SizedPlaceAddrBounds T b.place ⟨N * elemSz.raw⟩ elemAl⌝ ∗
          live_place_inbounds T b.place ⟨N * elemSz.raw⟩ := by
        rw [array_placeInboundsFor_eq]
      icases hinb_conv $$ Hinb_b with ⟨%hb_arr_bounds, #Hinb_sz⟩
      have h_adt_pair :
          ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64) := by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [arrayIndexMutSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, array_evalHiCarrier_array_adt,
          mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt,
          slice_evalHiCarrier_usize_adt]
      let pair_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64 :=
        cast h_adt_pair (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      obtain ⟨h_p1_eq, hidx_eq⟩ := slice_pair_cast_unpack hvalid hinf hnt hadt (.array (.typeVar 0) N) .Mut hsigIn
        (by rw [array_evalHiCarrier_array_adt, mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt])
        (by rw [hvalid.ctx.carrier_array]) hsz_u hal_u hres_u binds idx_raw hrel_idx h_adt_pair
      have hrel_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T)
          (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1) a_hi_sub.1 := by
        rw [h_p1_eq]
        exact (hvalid.bridge.rel_array (.typeVar 0) N H_T elemSz elemAl helay hwf_arr hres_T hres_arr _ a_hi_arr).mp hrel_arr
      obtain ⟨hlen_l1, hrel_get⟩ := list_forall2_cast_left _ (mem_carrier_typeVar hvalid.ctx hnt).symm
        pair_l1.1 a_hi_sub.1 hrel_f2
      let idx64 : Usize64 := cast (congrArg (fun k => UScalar k .Usize) hvalid.bridge.hptr64) idx_raw
      rcases hargs_fn with ⟨a0, a1, hfloc_eq⟩
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      rcases arg_ptrs with _ | ⟨ap0, _ | ⟨ap1, _ | _⟩⟩ <;> simp at hlen_ap
      have h_arr_mk : (H_arr.semInterp.resolvedTy.pointee).layout.metaKind = .None := rfl
      irevert Hargs; rw [hfloc_eq]; iintro Hargs
      iapply threadWP_fupd
      icases (extract_ptr_meta_nz_of_frame_args2_fst .Mutable H_arr.semInterp.resolvedTy.pointee h_arr_mk
          callee_fr a0 a1 ap0 ap1 b.place
          ((Value.Int idx_raw.val : MrValue),
            (uScalarHiTyRel (GF := GF) (Eff := Eff) pc .Usize (sliceUsizeAl T) hsz_u hal_u).semInterp.resolvedTy.ty)) $$
          Hargs with ⟨%⟨hmeta_b, _⟩, Hargs⟩
      irevert Hargs; rw [slice_arg_eq_mr_usize hvalid.bridge.hptr64 idx_raw, ← hfloc_eq]; iintro Hargs
      have h_bk_eq :
          (hvalid.ctx.tyCarriers ⟨0, hnt⟩ → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))) =
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by
        rw [hinfo_eq, show info.sig = arrayIndexMutSig N from hsig]
        dsimp only [BackClosureTuple]
        rw [arrayIndexMut_outlivesDagOrder]
        dsimp only [List.map, rightProdType, BackRegionClosure]
        rw [show (inferSigSlots (arrayIndexMutSig N)).sig.nestedInnerRegions = [] from
          arrayIndexMutSig_nestedInnerRegions N]
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
        rw [arrayIndexMut_mainInSlotTys, arrayIndexMut_mainOutSlotTys, hadt]
        simp [rightProdType, array_evalHiCarrier_array_adt, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt]
      have h_out_eq : hvalid.ctx.tyCarriers ⟨0, hnt⟩ = hvalid.ctx.carrier info.sig.output := by
        rw [hsigOut, hvalid.ctx.carrier_ref]; exact (mem_carrier_typeVar hvalid.ctx hnt).symm
      by_cases hix : idx64.toNat < a_hi_sub.1.length
      · have hix_l1 : pair_l1.2.toNat < pair_l1.1.length := by rw [← hidx_eq, hlen_l1]; exact hix
        let a_out0 : hvalid.ctx.carrier info.sig.output := cast h_out_eq (pair_l1.1[pair_l1.2.toNat]'hix_l1)
        let bk_fn : hvalid.ctx.tyCarriers ⟨0, hnt⟩ → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) :=
          fun el' => pure (pair_l1.1.set pair_l1.2.toNat el')
        let bk_raw : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap :=
          cast h_bk_eq bk_fn
        let res_val :
            (if info.sig.hasNonStaticMutSignature then
              hvalid.ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
            else hvalid.ctx.carrier info.sig.output) := cast (by simp [hmut_true]) (a_out0, bk_raw)
        have hit_eq :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (arrayIndexMutPolyITreeModel fd adtMap aliasFuel N hnt info hinf hsig hinfo_eq
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) = pure res_val := by
          unfold arrayIndexMutPolyITreeModel slice_index_mut_itree
          dsimp only; rw [dite_eq_left hix_l1, cast_cast]
          have h_eq_pl :
              (cast _ (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
                List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64) = pair_l1 := rfl
          have h_pair_eq :
              ((cast _ (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
                List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64).1[
                  (cast _ (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
                    List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64).2.toNat]'(by simpa only [h_eq_pl] using hix_l1),
                fun v' => (Pure.pure ((cast _ (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
                  List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64).1.set
                    (cast _ (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
                      List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64).2.toNat v') :
                  _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) =
              (pair_l1.1[pair_l1.2.toNat]'hix_l1, bk_fn) := rfl
          rw [h_pair_eq]
          exact mem_cast_itree_pair_eq _ h_out_eq h_bk_eq (by simp [hmut_true]) _ _ a_out0 bk_raw rfl rfl
        irevert Hwp; dsimp only; rw [hit_eq, wpWith_pure]; iintro Hwp
        imod Hwp with Hψ; imodintro
        ihave Hix_wp := Hcore $$ %b.place %a_hi_sub %vs_b %idx64
          %(fun p => iprop(⌜p.1 = a_hi_sub.1[idx64.toNat]'hix⌝ ∗ binds.Ψ res_val))
        iapply Hix_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([ap0, ap1])
          %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable H_arr.semInterp.resolvedTy.pointee)),
             (.Int idx64.val, .Int (IntType.usizeTy T))])
          %callee_ret_ty [] [Hown_b' Hpool_u Hψ Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · unfold arrayIndexMutLFnSpec
            isplitr; · ipureintro; exact ⟨rfl, hb_arr_bounds, hmeta_b, hal_b⟩
            isplitl [Hpool_u]; · iexact Hpool_u
            isplitl [Hown_b']; · iexact Hown_b'
            isplitr; · iexact Hinb_sz
            rw [slice_index_mut_itree_eq_pure a_hi_sub.1 idx64 hix, wpWith_pure]
            imodintro; isplitr; · ipureintro; rfl
            iexact Hψ
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
          iunfold arrayIndexMutLFnSpec at Hpost
          icases Hpost with ⟨%hix', %v_i, %hrv, Hpool_u', Hown_el, #Hinb_el, Hwand, %hx_eq, Hψ⟩
          iapply threadWP_fupd
          let p_elem := placeOffset b.place ⟨idx64.toNat * elemSz.raw⟩
          imod (loanAddrTok_alloc p_elem) with ⟨%ℓ_ret, #Haddr_ret⟩
          imodintro
          let b_ret : MutPlaceBind T GF Eff pc :=
            { innerTy := .typeVar 0, H_in := H_T, place := p_elem, loan := ℓ_ret }
          let retCur : CallBindCursor T GF Eff pc := { mutBinds := fun r => if r == .free 0 then [b_ret] else [] }
          iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hown_el Hwand Hpool'] Hpts
          · ipureintro; exact hjmp
          · isplitr [Hpool']
            · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
              iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
              isplitl [Hψ]; · iexact Hψ
              isplitl [Hpool_u']; · iexact Hpool_u'
              dsimp only [res_val]; rw [ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
              isplitl [Hown_el]
              · have h_rel_el : hvalid.bridge.rel (.typeVar 0) H_T hres_T
                    (cast (by rw [hsigOut]; exact hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Mut) a_out0)
                    (a_hi_sub.1[idx64.toNat]'hix) := by
                  have h_eq_car :
                      cast (by rw [hsigOut]; exact hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Mut) a_out0 =
                      cast (mem_carrier_typeVar hvalid.ctx hnt).symm (pair_l1.1[pair_l1.2.toNat]'hix_l1) := by
                    apply eq_of_heq; dsimp only [a_out0]
                    exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                  rw [h_eq_car]
                  have h_idx_get : a_hi_sub.1[idx64.toNat]'hix = a_hi_sub.1[pair_l1.2.toNat]'(hidx_eq ▸ hix) :=
                    array_getElem_eq_of_eq a_hi_sub.1 hix (hidx_eq ▸ hix) (congrArg UScalar.toNat hidx_eq)
                  rw [h_idx_get]; exact hrel_get pair_l1.2.toNat hix_l1 (hidx_eq ▸ hix)
                have hal_el : b_ret.place.aligned = true := by dsimp only [b_ret, p_elem, placeOffset]; exact hal_b
                iapply (slice_ownCallRet_ref_inner_mut_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt info a_out0 rv b_ret (.typeVar 0) H_T hb_tv hres_T hsigOut rfl rfl
                  v_i (a_hi_sub.1[idx64.toNat]'hix) ⟨hrv, hal_el, h_rel_el⟩)
                isplitr; · iexact Haddr_ret
                isplitl [Hown_el]; · rw [← hx_eq]; iexact Hown_el
                · rw [PlaceInboundsFor_sized helay]
                  isplitr
                  · ipureintro
                    exact sizedPlaceAddrBounds_arrayElem H_T helay hb_arr_bounds (a_hi_sub.2 ▸ hix)
                  · iexact Hinb_el
              isplitl [Hwand]
              · unfold BackTupleSpec
                rw [backTupleSpecAux_single _ _ _ _ _ _ _ _ _ _ _ hdag_eq hno_ni]
                unfold MainBackClosureSpec
                iintro %_TermPost' %a_in' %Ψ_back Hpool_b Hwire Hwp_back
                have hmi : mainInSlotTysAt info (.free 0) = [.typeVar 0] := by
                  rw [hinfo_eq, hsig]; exact arrayIndexMut_mainInSlotTys N
                have hmo : mainOutSlotTysAt info (.free 0) = [.array (.typeVar 0) N] := by
                  rw [hinfo_eq, hsig]; exact arrayIndexMut_mainOutSlotTys N
                have h_ret_mut : retCur.mutBinds (.free 0) = [b_ret] := by simp [retCur]
                have h_in_dir1 : (info.sig.output.directMutSlotTysAt (.free 0)).length = 1 := by
                  rw [hsigOut]; simp [SymTy.directMutSlotTysAt.eq_def]
                have h_in_proj0 : (info.sig.output.projMutSlotTysAt (.free 0)).length = 0 := by
                  rw [hsigOut]; simp [SymTy.projMutSlotTysAt.eq_def]
                have h_in_nest0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.output.nestedMutInnerSlotsAt (.free 0) else []).length = 0 := by
                  rw [hno_ni]; rfl
                let a_in_tv : hvalid.ctx.carrier (.typeVar 0) := cast (by rw [hmi]; rfl) a_in'
                have h_unpack_in : unpackRightProd hvalid.ctx (mainInSlotTysAt info (.free 0)) a_in' =
                    [⟨.typeVar 0, a_in_tv⟩] := by rw [mem_unpackRightProd_singleton hvalid.ctx hmi a_in']
                irevert Hwire; rw [h_ret_mut, h_unpack_in]; iintro Hwire
                icases (ownMainSlotTuple_direct_singleton_mp hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt (.free 0) _ _ _ h_in_dir1 h_in_proj0 h_in_nest0 b_ret (.typeVar 0) a_in_tv) $$ Hwire with Hmut_ret
                icases (ownMutBindPlace_elim_typeVar hvalid.env hvalid.ctx hvalid.bridge γt b_ret 0
                  hsized hres_T rfl a_in_tv) $$ Hmut_ret with ⟨%v_in', %a'_hi, %⟨_, hrel_a'⟩, _, Hown_ret, _⟩
                icases Hwand $$ %a'_hi %v_in' Hown_ret with ⟨%vs', Harr_upd⟩
                let a'_l1 : hvalid.ctx.tyCarriers ⟨0, hnt⟩ := cast (mem_carrier_typeVar hvalid.ctx hnt) a_in_tv
                let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) :=
                  cast (by rw [hmo]; simp [rightProdType, hvalid.ctx.carrier_array,
                    mem_carrier_typeVar hvalid.ctx hnt]) (pair_l1.1.set pair_l1.2.toNat a'_l1)
                have h_f2_ty :
                    BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                      hvalid.ctx.dicts info hvalid.ctx.adtMap =
                    (rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier) →
                      _root_.ITree.ITree (termE ⊕ₑ Eff)
                        (rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))) := by
                  dsimp only [BackClosureTuple]
                  rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                  simp only [hno_ni, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
                have hcl_eq := slice_cast_closure1_app (Eff := Eff)
                  (A_in := rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                  (A_out := rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                  (B_in := hvalid.ctx.tyCarriers ⟨0, hnt⟩) (B_out := List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
                  (F_back := BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                    hvalid.ctx.dicts info hvalid.ctx.adtMap)
                  h_bk_eq h_f2_ty
                  (by rw [hmi]; simp [rightProdType, mem_carrier_typeVar hvalid.ctx hnt])
                  (by rw [hmo]; simp [rightProdType, hvalid.ctx.carrier_array,
                    mem_carrier_typeVar hvalid.ctx hnt])
                  bk_fn a_in'
                have h_arg_cast : cast (by rw [hmi]; simp [rightProdType, mem_carrier_typeVar hvalid.ctx hnt] :
                    (hvalid.ctx.tyCarriers ⟨0, hnt⟩ = rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier))).symm a_in' =
                    a'_l1 := by
                  apply eq_of_heq; dsimp only [a'_l1, a_in_tv]
                  exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
                have hcl_eq' : (cast h_f2_ty bk_raw) a_in' = pure a_out := by
                  dsimp only [bk_raw]; rw [hcl_eq, h_arg_cast]; dsimp only [bk_fn]
                  have h_p_c : ∀ {A B : Type} (h : A = B) (x : A) (y : B), HEq x y →
                      cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h) (Pure.pure x) = Pure.pure y := by
                    intro A B h x y he; subst h; cases he; rfl
                  refine h_p_c (by rw [hmo]; simp [rightProdType, hvalid.ctx.carrier_array,
                    mem_carrier_typeVar hvalid.ctx hnt]) _ a_out ?_
                  dsimp only [a_out]; exact (cast_heq _ _).symm
                irevert Hwp_back; rw [hcl_eq', wpWith_pure]; iintro Hwp_back
                imod Hwp_back with Hψ_back
                imodintro
                iexists a_out
                isplitl [Hpool_b]; · iexact Hpool_b
                isplitr [Hψ_back]
                · rw [hmut_eq, hproj_eq, hnest_eq, hnest_proj_eq]
                  let a_out_arr : hvalid.ctx.carrier (.array (.typeVar 0) N) :=
                    cast (by rw [hvalid.ctx.carrier_array, mem_carrier_typeVar hvalid.ctx hnt])
                      (pair_l1.1.set pair_l1.2.toNat a'_l1)
                  have h_aout_eq : a_out = cast (by rw [hmo]; simp [rightProdType]) a_out_arr := by
                    apply eq_of_heq; dsimp only [a_out, a_out_arr]
                    exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
                  rw [h_aout_eq, mem_unpackRightProd_singleton_cast hvalid.ctx hmo a_out_arr]
                  have hd1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1 := by
                    rw [hsigIn]; simp [SymTy.directMutSlotTysAt.eq_def]
                  have hp0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0 := by
                    rw [hsigIn, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                    rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp
                  have hn0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                      info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt (.free 0)) else []).length = 0 := by
                    rw [hno_ni]; rfl
                  have hno_orig : (if info.sig.nestedInnerRegions.contains (.free 0) then
                      info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt (.free 0)) else []) = [] := by
                    rw [hno_ni]; rfl
                  iapply (ownMainSlotTuple_direct_singleton_mpr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                    γt (.free 0) _ _ _ _ _ hd1 hp0 hn0 (mem_projMutOrigAdtTysAt_flatMap_nil hp0) hno_orig
                    b (.array (.typeVar 0) N) a_out_arr
                    (({} : DagWirePreds T GF Eff pc hvalid.ctx).mainOutWire (.free 0))
                    (fun r => binds.shrBinds r ++ retCur.shrBinds r)
                    ({} : DagWirePreds T GF Eff pc hvalid.ctx).nestedInTicket)
                  let a'_arr : { xs : List H_T.HiTy // xs.length = N } :=
                    ⟨a_hi_sub.1.set idx64.toNat a'_hi, by simp [a_hi_sub.2]⟩
                  have hrel_upd : hvalid.bridge.rel (.array (.typeVar 0) N) H_arr hres_arr a_out_arr a'_arr := by
                    rw [hvalid.bridge.rel_array (.typeVar 0) N H_T elemSz elemAl helay hwf_arr hres_T hres_arr]
                    have h_set_eq :
                        cast (hvalid.ctx.carrier_array (.typeVar 0) N) a_out_arr =
                        (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1).set
                          idx64.toNat (cast (mem_carrier_typeVar hvalid.ctx hnt).symm a'_l1) := by
                      have h_cast_list :
                          cast (hvalid.ctx.carrier_array (.typeVar 0) N) a_out_arr =
                          cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm)
                            (pair_l1.1.set pair_l1.2.toNat a'_l1) := by
                        apply eq_of_heq; dsimp only [a_out_arr]
                        exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                      rw [h_cast_list]; dsimp only [idx64]; rw [hidx_eq]
                      have h_map_set : ∀ {A B : Type} (h : A = B) (l : List A) (i : Nat) (x : A),
                          cast (congrArg List h) (l.set i x) = (cast (congrArg List h) l).set i (cast h x) := by
                        intro A B h l i x; subst h; rfl
                      exact h_map_set (mem_carrier_typeVar hvalid.ctx hnt).symm pair_l1.1 pair_l1.2.toNat a'_l1
                    rw [h_set_eq]
                    have h_a'_eq : cast (mem_carrier_typeVar hvalid.ctx hnt).symm a'_l1 = a_in_tv := by
                      apply eq_of_heq; dsimp only [a'_l1]; exact (cast_heq _ _).trans (cast_heq _ _)
                    rw [h_a'_eq]
                    exact forall2_rel_set hrel_f2 idx64.toNat hrel_a'
                  iapply (ownMutBindPlace_restore_array_typeVar0 hvalid.bridge γt b helay hwf_arr hres_T
                    hb_nb her_b a_out_arr a'_arr (.array vs') hal_b hrel_upd)
                  isplitr; · iexact Haddr_b
                  isplitl [Harr_upd]; · iexact Harr_upd
                  iexact Hinb_b
                · iexact Hψ_back
              · iapply (ShrReturnWands_of_noCompound binds retCur γt (by
                  intro ρ hρ; rw [hact, List.mem_singleton] at hρ; subst hρ; exact hcomp_eq))
                rw [hact]
                iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                iintro _; rw [hshr_eq]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
            · iexact Hpool'
      · have hix_l1 : ¬ (pair_l1.2.toNat < pair_l1.1.length) := by rw [← hidx_eq, hlen_l1]; exact hix
        have hit_ab :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (arrayIndexMutPolyITreeModel fd adtMap aliasFuel N hnt info hinf hsig hinfo_eq
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) = TermE.term .Abort := by
          unfold arrayIndexMutPolyITreeModel slice_index_mut_itree
          dsimp only; rw [dite_eq_right hix_l1, cast_cast]
          have h_cast_ab : ∀ {A B : Type}
              (hIT : _root_.ITree.ITree (termE ⊕ₑ Eff) A = _root_.ITree.ITree (termE ⊕ₑ Eff) B)
              (hAB : A = B), cast hIT (TermE.term .Abort) = TermE.term .Abort := fun hIT hAB => by subst hAB; rfl
          have h_ty_it :
              (hvalid.ctx.tyCarriers ⟨0, hnt⟩ ×
                (hvalid.ctx.tyCarriers ⟨0, hnt⟩ → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) =
              (if info.sig.hasNonStaticMutSignature then
                hvalid.ctx.carrier info.sig.output ×
                BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
              else hvalid.ctx.carrier info.sig.output) := by
            rw [hmut_true]; simp only [↓reduceIte]; rw [← h_out_eq, h_bk_eq]
          exact h_cast_ab _ h_ty_it
        irevert Hwp; dsimp only; rw [hit_ab, wpWith_term_eq]; iintro Hterm
        imod Hterm with Hterm; imodintro
        have Hwp_ab_lem : TermPost .Abort ⊢@{IProp GF}
            wpWith (MSpecs γt) ⊤ TermPost (slice_index_mut_itree (Eff := Eff) a_hi_sub.1 idx64)
              (fun _ => iprop(⌜False⌝)) := by
          rw [slice_index_mut_itree_eq_abort a_hi_sub.1 idx64 (Nat.le_of_not_lt hix), wpWith_term_eq]
          iintro Ht; imodintro; iexact Ht
        ihave Hwp_ab := Hwp_ab_lem $$ Hterm
        ihave Hix_wp := Hcore $$ %b.place %a_hi_sub %vs_b %idx64 %(fun _ => iprop(⌜False⌝))
        iapply Hix_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([ap0, ap1])
          %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable H_arr.semInterp.resolvedTy.pointee)),
             (.Int idx64.val, .Int (IntType.usizeTy T))])
          %callee_ret_ty [] [Hown_b' Hpool_u Hwp_ab Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · unfold arrayIndexMutLFnSpec
            isplitr; · ipureintro; exact ⟨rfl, hb_arr_bounds, hmeta_b, hal_b⟩
            isplitl [Hpool_u]; · iexact Hpool_u
            isplitl [Hown_b']; · iexact Hown_b'
            isplitr; · iexact Hinb_sz
            iexact Hwp_ab
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, _⟩ _
          irevert Hpost; dsimp only [arrayIndexMutLFnSpec]
          iintro ⟨%_, %_, %_, _, _, _, _, %hf⟩
          exact False.elim hf

/-- Canonical `ExternFunCharon` builder for `<[T; N]>::index_mut`. -/
noncomputable def mkArrayIndexMutExternFunCharon
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat) (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel)
    (N : Nat) (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = arrayIndexMutSig N) (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (fnName : FnName) (mfn : MiniRust.Function)
          (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
          (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
          (hwf_arr : (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
          (p_arr : MrPlace) (xs : { xs : List H_T.HiTy // xs.length = N }) (vs : List LLBCVal) (idx : Usize64)
          (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T⌝ -∗
          lfn_wp pc TermPost mfn
            (arrayIndexMutLFnSpec MSpecs TermPost H_T N elemSz elemAl helay hwf_arr p_arr xs vs idx Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (_hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        ∃ (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align),
          H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl) ∧
          (_root_.MiniRust.Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog ∧
          ∃ (a0 a1 : LocalName), hvalid.env.resolve? (.typeVar 0) = some H_T ∧ mfn.args = [a0, a1]) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel := arrayIndexMutPolyITreeModel fd adtMap aliasFuel N hnt info hinf hsig hinfo_eq
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_T, elemSz, elemAl, _helay, _hwf_arr, a0, a1, hres_T, hargs_fn⟩ :=
      hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (arrayIndexMut_aeneasPolyFnSpec_of_core hptr8 MSpecs TermPost hvalid N info hinf hsig hinfo_eq
      hnt hadt hres_T _helay _hwf_arr binds mfn ⟨a0, a1, hargs_fn⟩ fnEnv.opaqueSpec)
    iintro %p_arr %xs %vs %idx %Ψ
    ihave Hc := hCore $$ [Hsglob Hspecs]
    · isplitr; · iexact Hsglob
      iexact Hspecs
    iapply Hc $$ %hvalid %hinst %fnName %mfn %H_T %elemSz %elemAl %_helay %_hwf_arr %p_arr %xs %vs %idx %Ψ []
    ipureintro; exact ⟨hkey, hfn, hres_T⟩

end ArrayIndexSection

/-! ### 4.2 `<[T]>::split_at` & `<[T]>::split_at_mut` (`aeneasPolyFnSpec` & `ExternFunCharon`) -/

section SliceSplitAtHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem slice_evalHiCarrier_tuple2_adt {krate : Crate} {fd : FunDecl}
    (tyC : Fin fd.generics.numTypes → Type) (cV : Fin fd.generics.numConsts → Int)
    {lay : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyC cV lay) (adtMap : AdtCarrierMap)
    (τ₀ τ₁ : SymTy) :
    evalHiCarrier krate fd tyC cV dicts (.tuple [τ₀, τ₁]) adtMap =
      (evalHiCarrier krate fd tyC cV dicts τ₀ adtMap ×
       evalHiCarrier krate fd tyC cV dicts τ₁ adtMap) := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
  simp [rightProdType]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem placeInboundsFor_sliceSplitPlaces_fst (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    {p : MrPlace} {mid len : Nat}
    (haddr : SliceAddrBounds T p (sliceElemSz H_T hsized) len)
    (hal : (sliceElemAl H_T hsized).isAligned p.ptr.thin_pointer.addr = true)
    (hm : mid ≤ len) :
    let elemSz := sliceElemSz H_T hsized
    let pL := (sliceSplitPlaces p elemSz mid len).1
    live_place_inbounds T pL ⟨mid * elemSz.raw⟩ ⊢@{IProp GF}
      PlaceInboundsFor (sliceHiTyRel H_T hsized) pL := by
  intro elemSz pL
  rw [placeInboundsFor_sliceHiTyRel H_T hsized pL]
  have hmL : pL.ptr.metadata = some (.ElementCount (Int.ofNat mid)) := rfl
  rw [SlicePlaceInbounds_of_len hmL]
  have haddrL : pL.ptr.thin_pointer.addr = p.ptr.thin_pointer.addr := rfl
  have hbL : SlicePlaceAddrBounds T pL elemSz mid := by
    unfold SlicePlaceAddrBounds; rw [haddrL]; exact haddr.mono_le hm
  iintro #HinbL
  isplitr; · ipureintro; rw [haddrL]; exact hal
  isplitr; · ipureintro; exact ⟨Int.natCast_nonneg mid, hbL⟩
  iexact HinbL

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem placeInboundsFor_sliceSplitPlaces_snd (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    {p : MrPlace} {mid len : Nat}
    (haddr : SliceAddrBounds T p (sliceElemSz H_T hsized) len)
    (hal : (sliceElemAl H_T hsized).isAligned p.ptr.thin_pointer.addr = true)
    (hm : mid ≤ len) :
    let elemSz := sliceElemSz H_T hsized
    let pR := (sliceSplitPlaces p elemSz mid len).2
    live_place_inbounds T pR ⟨(len - mid) * elemSz.raw⟩ ⊢@{IProp GF}
      PlaceInboundsFor (sliceHiTyRel H_T hsized) pR := by
  intro elemSz pR
  let elemAl := sliceElemAl H_T hsized
  have hdvd : elemSz.bytes % elemAl.bytes = 0 :=
    Ty.wf_layout_sized_aligned T pc.env.prog H_T.semInterp.resolvedTy.ty elemSz elemAl
      H_T.semInterp.tyWf.ty_wf (sliceElem_layout H_T hsized)
  rw [placeInboundsFor_sliceHiTyRel H_T hsized pR]
  have hmR : pR.ptr.metadata = some (.ElementCount (Int.ofNat (len - mid))) := rfl
  rw [SlicePlaceInbounds_of_len hmR]
  have haddrR : pR.ptr.thin_pointer.addr = (sliceElemPlace p elemSz mid).ptr.thin_pointer.addr := rfl
  have hmul_mid : (⟨mid * elemSz.raw⟩ : Size).bytes = elemSz.bytes * Int.ofNat mid := by
    simp only [Size.bytes, Int.ofNat_eq_natCast, ← Int.natCast_mul, Nat.mul_comm]
  have hbR : SlicePlaceAddrBounds T pR elemSz (len - mid) := by
    unfold SlicePlaceAddrBounds
    rw [haddrR, sliceElemPlace_addr]
    refine ⟨Int.lt_of_lt_of_le haddr.1 (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)),
      ?_, (haddr.mono_le (Nat.sub_le len mid)).2.2.1, ?_⟩
    · rw [hmul_mid]; exact (haddr.mono_le hm).2.2.2
    · have hend :
          (p.ptr.thin_pointer.addr + (⟨mid * elemSz.raw⟩ : Size).bytes) +
            elemSz.bytes * Int.ofNat (len - mid) =
          p.ptr.thin_pointer.addr + elemSz.bytes * Int.ofNat len := by
        rw [hmul_mid, Int.add_assoc]
        congr 1
        simp only [Size.bytes, Int.ofNat_eq_natCast, ← Int.natCast_mul, ← Int.natCast_add]
        congr 1
        rw [← Nat.mul_add, Nat.add_sub_of_le hm]
      rw [hend]; exact haddr.2.2.2
  iintro #HinbR
  isplitr
  · ipureintro; rw [haddrR, sliceElemPlace_addr]; exact array_elem_aligned_step hal hdvd mid
  isplitr; · ipureintro; exact ⟨Int.natCast_nonneg _, hbR⟩
  iexact HinbR

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_ownCallRet_tuple2_shr_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (info : InferredSigSlots)
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue)
    (bL bR : ShrPlaceBind T GF Eff pc)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hres_sl : env.resolve? (.slice (.typeVar 0)) = some (sliceHiTyRel H_T hsized))
    (h_out : info.sig.output = .tuple [.ref (.free 0) (.slice (.typeVar 0)) .Shared,
        .ref (.free 0) (.slice (.typeVar 0)) .Shared])
    (h_bL : bL.innerTy = .slice (.typeVar 0) ∧ bL.H_in = sliceHiTyRel H_T hsized)
    (h_bR : bR.innerTy = .slice (.typeVar 0) ∧ bR.H_in = sliceHiTyRel H_T hsized)
    (h_rv : rv = .Tuple [.Ptr bL.place.ptr, .Ptr bR.place.ptr])
    (halL : bL.place.aligned = true) (halR : bR.place.aligned = true)
    (aL_hi aR_hi : List H_T.HiTy)
    (hrelL : bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized) hres_sl
      (cast (ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
        (cast (ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Shared,
            .ref (.free 0) (.slice (.typeVar 0)) .Shared]) (cast (by rw [h_out]) a_ret)).1) aL_hi)
    (hrelR : bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized) hres_sl
      (cast (ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
        (cast (ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Shared,
            .ref (.free 0) (.slice (.typeVar 0)) .Shared]) (cast (by rw [h_out]) a_ret)).2) aR_hi)
    (h_aL : aL_hi = cast (congrArg HiTyRel.HiTy h_bL.2) bL.a_hi)
    (h_aR : aR_hi = cast (congrArg HiTyRel.HiTy h_bR.2) bR.a_hi) :
    (bL.loan ↦addr bL.place) ∗ bL.H_in.shrHiPlace γt bL.q bL.place bL.a_hi bL.w bL.u ∗ PlaceInboundsFor bL.H_in bL.place ∗
      (bR.loan ↦addr bR.place) ∗ bR.H_in.shrHiPlace γt bR.q bR.place bR.a_hi bR.w bR.u ∗ PlaceInboundsFor bR.H_in bR.place ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec
        { shrBinds := fun r => if r == .free 0 then [bL, bR] else [] } γt a_ret rv := by
  let H_sl := sliceHiTyRel H_T hsized
  let retCur : CallBindCursor T GF Eff pc := { shrBinds := fun r => if r == .free 0 then [bL, bR] else [] }
  let refSlTy : _root_.MiniRust.Ty := .Ptr (.Ref .Immutable H_sl.semInterp.resolvedTy.pointee)
  let ty_ret : _root_.MiniRust.Ty := .Tuple [(Size.ZERO, refSlTy), (Size.ZERO, refSlTy)] ⟨Size.ZERO, Align.ONE, none⟩ none
  change _ ⊢@{IProp GF} OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv
  have hb_sl : (SymTy.slice (.typeVar 0)).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTy.hasBorrows.eq_def]
  have hb_ref : (SymTy.ref (.free 0) (.slice (.typeVar 0)) .Shared).hasBorrows = true := by
    rw [SymTy.hasBorrows.eq_def]
  have hb_tup : (SymTy.tuple [.ref (.free 0) (.slice (.typeVar 0)) .Shared,
      .ref (.free 0) (.slice (.typeVar 0)) .Shared]).hasBorrows = true := by
    rw [SymTy.hasBorrows.eq_def]; simp [hb_ref]
  have hpopL : popCallShrBind retCur (.free 0) = (some bL, { shrBinds := fun r => if r == .free 0 then [bR] else [] }) := by
    unfold popCallShrBind retCur; simp only [beq_self_eq_true, ↓reduceIte]; congr 2; funext r; split <;> simp_all
  have hpopR : popCallShrBind { shrBinds := fun r => if r == .free 0 then [bR] else [] } (.free 0) =
      (some bR, { shrBinds := fun _ => [] }) := by
    unfold popCallShrBind; simp only [beq_self_eq_true, ↓reduceIte]; congr 2; funext r; split <;> simp_all
  have hpop_stepL : ∀ a₀,
      popCallValBindsVal ctx opaqueSpec γt false (.ref (.free 0) (.slice (.typeVar 0)) .Shared) a₀ retCur =
      (true, { shrBinds := fun r => if r == .free 0 then [bR] else [] }) := fun a₀ => by
    rw [popCallValBindsVal_ref_shr_borrowFree ctx opaqueSpec γt false (.free 0) (.slice (.typeVar 0)) a₀ retCur hb_sl, hpopL]; rfl
  have hpop_stepR : ∀ a₁,
      popCallValBindsVal ctx opaqueSpec γt false (.ref (.free 0) (.slice (.typeVar 0)) .Shared) a₁
        { shrBinds := fun r => if r == .free 0 then [bR] else [] } =
      (true, { shrBinds := fun _ => [] }) := fun a₁ => by
    rw [popCallValBindsVal_ref_shr_borrowFree ctx opaqueSpec γt false (.free 0) (.slice (.typeVar 0)) a₁ _ hb_sl, hpopR]; rfl
  have h_pop_congr :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂),
        HEq a₁ a₂ →
        popCallValBindsVal ctx opaqueSpec γt false τ₁ a₁ retCur =
          popCallValBindsVal ctx opaqueSpec γt false τ₂ a₂ retCur := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  have h_pop_eq : popCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret retCur =
      (true, ({ shrBinds := fun _ => [] } : CallBindCursor T GF Eff pc)) := by
    rw [h_pop_congr _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
        popCallValBindsVal.eq_def]
    simp only [hb_tup, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [mem_popCallValListBindsVal_pair_eq ctx opaqueSpec γt rfl _ retCur]
    dsimp only; rw [hpop_stepL]; dsimp only; rw [hpop_stepR]
  have h_core_eq : ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂),
      HEq a₁ a₂ → ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ a₁ rv ty_ret retCur =
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ a₂ rv ty_ret retCur := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  have h_mr : mrTupleParts? rv ty_ret = some [(.Ptr bL.place.ptr, refSlTy), (.Ptr bR.place.ptr, refSlTy)] := by
    rw [h_rv]; unfold mrTupleParts? ty_ret; rfl
  unfold OwnCallRet
  iintro ⟨HaddrL, HshrL, #HinbL, HaddrR, HshrR, #HinbR⟩
  iexists ty_ret
  isplitr; · ipureintro; rw [h_pop_eq]; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  rw [h_core_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm]
  rw [ownCallValCore.eq_def]
  simp only [hb_tup, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h_mr]
  simp only [List.length, ↓reduceDIte]
  rw [mem_unpackRightProd_pair ctx (xs := [.ref (.free 0) (.slice (.typeVar 0)) .Shared,
    .ref (.free 0) (.slice (.typeVar 0)) .Shared]) rfl]
  rw [ownCallValListCore.eq_def]; simp only [dite_eq_left, cast_eq]
  rw [hpop_stepL]
  rw [ownCallValListCore.eq_def]; simp only [dite_eq_left, cast_eq]
  rw [ownCallValListCore.eq_def]; dsimp only
  isplitl [HaddrL HshrL]
  · rw [ownCallValCore.eq_def]
    simp only [hb_ref, hpopL, hb_sl, Bool.not_true, Bool.not_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hnone; rw [hres_sl] at hnone; cases hnone
    · rename_i H' h'
      have hH_eq : H' = H_sl := by rw [hres_sl] at h'; cases h'; rfl
      subst hH_eq; iexists h_bL.2
      isplitr
      · ipureintro
        refine ⟨trivial, rfl, halL, congrArg SymTy.eraseSlotTy h_bL.1, by rw [h_bL.1]; exact hb_sl, ?_⟩
        have h_rec : @Eq ((sliceHiTyRel H_T hsized).HiTy) (h_bL.2 ▸ bL.a_hi) aL_hi := by
          have h_rec_heq : ∀ {H₁ H₂ : HiTyRel T GF Eff pc} (h : H₁ = H₂) (a : H₁.HiTy),
              HEq (h ▸ a) a := fun h a => by subst h; rfl
          exact eq_of_heq ((h_rec_heq h_bL.2 bL.a_hi).trans ((heq_of_eq h_aL).trans (cast_heq _ _)).symm)
        exact (congrArg (bridge.rel _ _ hres_sl _) h_rec).mpr hrelL
      · isplitl [HaddrL]; · iexact HaddrL
        isplitl [HshrL]; · iexact HshrL
        iexact HinbL
  · isplitl [HaddrR HshrR]
    · rw [ownCallValCore.eq_def]
      simp only [hb_ref, hpopR, hb_sl, Bool.not_true, Bool.not_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hnone; rw [hres_sl] at hnone; cases hnone
      · rename_i H' h'
        have hH_eq : H' = H_sl := by rw [hres_sl] at h'; cases h'; rfl
        subst hH_eq; iexists h_bR.2
        isplitr
        · ipureintro
          refine ⟨trivial, rfl, halR, congrArg SymTy.eraseSlotTy h_bR.1, by rw [h_bR.1]; exact hb_sl, ?_⟩
          have h_rec : @Eq ((sliceHiTyRel H_T hsized).HiTy) (h_bR.2 ▸ bR.a_hi) aR_hi := by
            have h_rec_heq : ∀ {H₁ H₂ : HiTyRel T GF Eff pc} (h : H₁ = H₂) (a : H₁.HiTy),
                HEq (h ▸ a) a := fun h a => by subst h; rfl
            exact eq_of_heq ((h_rec_heq h_bR.2 bR.a_hi).trans ((heq_of_eq h_aR).trans (cast_heq _ _)).symm)
          exact (congrArg (bridge.rel _ _ hres_sl _) h_rec).mpr hrelR
        · isplitl [HaddrR]; · iexact HaddrR
          isplitl [HshrR]; · iexact HshrR
          iexact HinbR
    · itrivial

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_ownCallRet_tuple2_mut_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (info : InferredSigSlots)
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue)
    (bL bR : MutPlaceBind T GF Eff pc)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hres_sl : env.resolve? (.slice (.typeVar 0)) = some (sliceHiTyRel H_T hsized))
    (h_out : info.sig.output = .tuple [.ref (.free 0) (.slice (.typeVar 0)) .Mut,
        .ref (.free 0) (.slice (.typeVar 0)) .Mut])
    (h_bL : bL.innerTy = .slice (.typeVar 0) ∧ bL.H_in = sliceHiTyRel H_T hsized)
    (h_bR : bR.innerTy = .slice (.typeVar 0) ∧ bR.H_in = sliceHiTyRel H_T hsized)
    (h_rv : rv = .Tuple [.Ptr bL.place.ptr, .Ptr bR.place.ptr])
    (halL : bL.place.aligned = true) (halR : bR.place.aligned = true)
    (vL vR : LLBCVal) (aL_hi aR_hi : List H_T.HiTy)
    (hrelL : bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized) hres_sl
      (cast (ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Mut)
        (cast (ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Mut,
            .ref (.free 0) (.slice (.typeVar 0)) .Mut]) (cast (by rw [h_out]) a_ret)).1) aL_hi)
    (hrelR : bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized) hres_sl
      (cast (ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Mut)
        (cast (ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Mut,
            .ref (.free 0) (.slice (.typeVar 0)) .Mut]) (cast (by rw [h_out]) a_ret)).2) aR_hi) :
    (bL.loan ↦addr bL.place) ∗ (sliceHiTyRel H_T hsized).ownHiPlace γt bL.place aL_hi vL ∗
      PlaceInboundsFor (sliceHiTyRel H_T hsized) bL.place ∗
      (bR.loan ↦addr bR.place) ∗ (sliceHiTyRel H_T hsized).ownHiPlace γt bR.place aR_hi vR ∗
      PlaceInboundsFor (sliceHiTyRel H_T hsized) bR.place ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec
        { mutBinds := fun r => if r == .free 0 then [bL, bR] else [] } γt a_ret rv := by
  let H_sl := sliceHiTyRel H_T hsized
  let retCur : CallBindCursor T GF Eff pc := { mutBinds := fun r => if r == .free 0 then [bL, bR] else [] }
  let refSlTy : _root_.MiniRust.Ty := .Ptr (.Ref .Mutable H_sl.semInterp.resolvedTy.pointee)
  let ty_ret : _root_.MiniRust.Ty := .Tuple [(Size.ZERO, refSlTy), (Size.ZERO, refSlTy)] ⟨Size.ZERO, Align.ONE, none⟩ none
  change _ ⊢@{IProp GF} OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv
  have hb_sl : (SymTy.slice (.typeVar 0)).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTy.hasBorrows.eq_def]
  have hb_ref : (SymTy.ref (.free 0) (.slice (.typeVar 0)) .Mut).hasBorrows = true := by
    rw [SymTy.hasBorrows.eq_def]
  have hb_tup : (SymTy.tuple [.ref (.free 0) (.slice (.typeVar 0)) .Mut,
      .ref (.free 0) (.slice (.typeVar 0)) .Mut]).hasBorrows = true := by
    rw [SymTy.hasBorrows.eq_def]; simp [hb_ref]
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  have hpopL : popCallMutBind false retCur (.free 0) = (some bL, { mutBinds := fun r => if r == .free 0 then [bR] else [] }) := by
    unfold popCallMutBind retCur; simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    congr 2; funext r; split <;> simp_all
  have hpopR : popCallMutBind false { mutBinds := fun r => if r == .free 0 then [bR] else [] } (.free 0) =
      (some bR, { mutBinds := fun _ => [] }) := by
    unfold popCallMutBind; simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    congr 2; funext r; split <;> simp_all
  have hpop_stepL : ∀ a₀,
      popCallValBindsVal ctx opaqueSpec γt false (.ref (.free 0) (.slice (.typeVar 0)) .Mut) a₀ retCur =
      (true, { mutBinds := fun r => if r == .free 0 then [bR] else [] }) := fun a₀ => by
    rw [popCallValBindsVal_ref_mut_borrowFree ctx opaqueSpec γt false (.free 0) (.slice (.typeVar 0)) a₀ retCur hne0 hb_sl, hpopL]
  have hpop_stepR : ∀ a₁,
      popCallValBindsVal ctx opaqueSpec γt false (.ref (.free 0) (.slice (.typeVar 0)) .Mut) a₁
        { mutBinds := fun r => if r == .free 0 then [bR] else [] } =
      (true, { mutBinds := fun _ => [] }) := fun a₁ => by
    rw [popCallValBindsVal_ref_mut_borrowFree ctx opaqueSpec γt false (.free 0) (.slice (.typeVar 0)) a₁ _ hne0 hb_sl, hpopR]
  have h_pop_congr :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂),
        HEq a₁ a₂ →
        popCallValBindsVal ctx opaqueSpec γt false τ₁ a₁ retCur =
          popCallValBindsVal ctx opaqueSpec γt false τ₂ a₂ retCur := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  have h_pop_eq : popCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret retCur =
      (true, ({ mutBinds := fun _ => [] } : CallBindCursor T GF Eff pc)) := by
    rw [h_pop_congr _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
        popCallValBindsVal.eq_def]
    simp only [hb_tup, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [mem_popCallValListBindsVal_pair_eq ctx opaqueSpec γt rfl _ retCur]
    dsimp only; rw [hpop_stepL]; dsimp only; rw [hpop_stepR]
  have h_core_eq : ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂),
      HEq a₁ a₂ → ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ a₁ rv ty_ret retCur =
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ a₂ rv ty_ret retCur := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  have h_mr : mrTupleParts? rv ty_ret = some [(.Ptr bL.place.ptr, refSlTy), (.Ptr bR.place.ptr, refSlTy)] := by
    rw [h_rv]; unfold mrTupleParts? ty_ret; rfl
  unfold OwnCallRet
  iintro ⟨HaddrL, HownL, #HinbL, HaddrR, HownR, #HinbR⟩
  iexists ty_ret
  isplitr; · ipureintro; rw [h_pop_eq]; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  rw [h_core_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm]
  rw [ownCallValCore.eq_def]
  simp only [hb_tup, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h_mr]
  simp only [List.length, ↓reduceDIte]
  rw [mem_unpackRightProd_pair ctx (xs := [.ref (.free 0) (.slice (.typeVar 0)) .Mut,
    .ref (.free 0) (.slice (.typeVar 0)) .Mut]) rfl]
  rw [ownCallValListCore.eq_def]; simp only [dite_eq_left, cast_eq]
  rw [hpop_stepL]
  rw [ownCallValListCore.eq_def]; simp only [dite_eq_left, cast_eq]
  rw [ownCallValListCore.eq_def]; dsimp only
  isplitl [HaddrL HownL]
  · rw [mem_ownCallValCore_ref_mut_borrowFree _ _ _ _ _ _ _ _ _ _ _ _ hne0 hb_sl, hpopL]
    dsimp only; split
    · rename_i hnone; rw [hres_sl] at hnone; cases hnone
    · rename_i H' h'
      have hH_eq : H' = H_sl := by rw [hres_sl] at h'; cases h'; rfl
      subst hH_eq; iexists vL, aL_hi
      isplitr
      · ipureintro
        refine ⟨rfl, rfl, halL, congrArg SymTy.eraseSlotTy h_bL.1, by rw [h_bL.1]; exact hb_sl, h_bL.2, ?_⟩
        simpa using hrelL
      · isplitl [HaddrL]; · iexact HaddrL
        isplitl [HownL]; · iexact HownL
        iexact HinbL
  · isplitl [HaddrR HownR]
    · rw [mem_ownCallValCore_ref_mut_borrowFree _ _ _ _ _ _ _ _ _ _ _ _ hne0 hb_sl, hpopR]
      dsimp only; split
      · rename_i hnone; rw [hres_sl] at hnone; cases hnone
      · rename_i H' h'
        have hH_eq : H' = H_sl := by rw [hres_sl] at h'; cases h'; rfl
        subst hH_eq; iexists vR, aR_hi
        isplitr
        · ipureintro
          refine ⟨rfl, rfl, halR, congrArg SymTy.eraseSlotTy h_bR.1, by rw [h_bR.1]; exact hb_sl, h_bR.2, ?_⟩
          simpa using hrelR
        · isplitl [HaddrR]; · iexact HaddrR
          isplitl [HownR]; · iexact HownR
          iexact HinbR
    · itrivial

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem ownMainSlotTuple_direct_pair_mp {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ : RegionVar)
    (dirLen projLen nestLen : Nat)
    {projOrigAdtTys nestOrigTys : List SymTy}
    {projBinds : List (List (MutPlaceBind T GF Eff pc))}
    {nestBinds : List (MutPlaceBind T GF Eff pc)}
    {nestProjBinds : List (List (MutPlaceBind T GF Eff pc))}
    (hd2 : dirLen = 2) (hp0 : projLen = 0) (hn0 : nestLen = 0)
    (bL bR : MutPlaceBind T GF Eff pc) (τ₀ τ₁ : SymTy)
    (x₀ : ctx.carrier τ₀) (x₁ : ctx.carrier τ₁)
    {wirePred : Nat → (τ' : SymTy) → ctx.carrier τ' → IProp GF}
    {shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)}
    {mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF} :
    OwnMainSlotTuple env ctx bridge opaqueSpec γt ρ dirLen projLen nestLen
      projOrigAdtTys nestOrigTys [bL, bR] projBinds nestBinds nestProjBinds
      wirePred [⟨τ₀, x₀⟩, ⟨τ₁, x₁⟩] shrPool mutNestedTicket ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt bL τ₀ x₀ shrPool mutNestedTicket opaqueSpec ∗
      OwnMutBindPlace env ctx bridge γt bR τ₁ x₁ shrPool mutNestedTicket opaqueSpec := by
  subst hd2; subst hp0; subst hn0
  unfold OwnMainSlotTuple
  dsimp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    OwnMutBindSlotsExact]
  iintro ⟨⟨HL, HR, _⟩, _⟩
  isplitl [HL]; · iexact HL
  iexact HR

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem ownMutBindPlace_elim_slice_typeVar0 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b : MutPlaceBind T GF Eff pc)
    {H_T : HiTyRel T GF Eff pc} (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hres_T : env.resolve? (.typeVar 0) = some H_T)
    (hb_in : b.innerTy = .slice (.typeVar 0))
    (a_slot : ctx.carrier (.slice (.typeVar 0)))
    {shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)}
    {mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF}
    {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc} :
    OwnMutBindPlace env ctx bridge γt b (.slice (.typeVar 0)) a_slot shrPool mutNestedTicket opaqueSpec ⊢@{IProp GF}
      ∃ (vs : List LLBCVal) (a_hi : List H_T.HiTy),
        ⌜b.place.aligned = true ∧
          bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized)
            (resolveSymHiTyRel?_slice_typeVar0 env hres_T hsized) a_slot a_hi⌝ ∗
        (b.loan ↦addr b.place) ∗
        (sliceHiTyRel H_T hsized).ownHiPlace γt b.place a_hi (.slice vs) := by
  have hres_sl := resolveSymHiTyRel?_slice_typeVar0 env hres_T hsized
  rcases b with ⟨b_inner, b_H, b_pl, b_ln, b_ty⟩
  dsimp only at hb_in ⊢; subst hb_in
  unfold OwnMutBindPlace; dsimp only
  split
  · rename_i H_b hres_b
    have hH_eq : H_b = sliceHiTyRel H_T hsized := by rw [hres_sl] at hres_b; cases hres_b; rfl
    subst hH_eq
    have he : (SymTy.slice (.typeVar 0)).eraseSlotTy = (SymTy.slice (.typeVar 0)).eraseSlotTy := rfl
    rw [dite_eq_left he]
    iintro ⟨%v_in, %a_hi, %⟨hal, hrel⟩, Haddr, Hown, _⟩
    icases (sliceOwnHiPlace_val_eq_slice H_T hsized γt b_pl a_hi v_in) $$ Hown with ⟨%vs, _, Hown'⟩
    iexists vs, a_hi
    isplitr; · ipureintro; exact ⟨hal, by simpa using hrel⟩
    isplitl [Haddr]; · iexact Haddr
    iexact Hown'
  · rename_i hnone; rw [hres_sl] at hnone; cases hnone

end SliceSplitAtHelpers

section SliceSplitAtSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `<[T]>::split_at(&[T], usize) -> (&[T], &[T])`. -/
noncomputable def sliceSplitAtLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (q : Qp) (p_slice : MrPlace)
    (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
    (mid : Usize64) (Ψ : List H_T.HiTy × List H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args :=
    let elemSz := sliceElemSz H_T hsized
    let refSlTy := Ty.Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)
    iprop(
      ⌜args = [(.Ptr p_slice.ptr, refSlTy), (.Int mid.val, .Int (IntType.usizeTy T))] ∧
        SliceAddrBounds T p_slice elemSz xs.length ∧
        p_slice.ptr.metadata = some (.ElementCount (Int.ofNat xs.length)) ∧
        p_slice.aligned = true⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us) ∗
      live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      wpWith (MSpecs γt) ⊤ TermPost (slice_split_at_itree xs mid) Ψ)
  Post γt rv :=
    let elemSz := sliceElemSz H_T hsized
    let pLR := sliceSplitPlaces p_slice elemSz mid.toNat xs.length
    iprop(
      ∃ _hm : mid.toNat ≤ xs.length,
        ⌜rv = .Tuple [.Ptr pLR.1.ptr, .Ptr pLR.2.ptr]⌝ ∗
        NaPool γt (↑unsyncN) ∗
        (sliceHiTyRel H_T hsized).shrHiPlace γt q pLR.1 (xs.take mid.toNat) (ws.take mid.toNat) (.slice (us.take mid.toNat)) ∗
        (sliceHiTyRel H_T hsized).shrHiPlace γt q pLR.2 (xs.drop mid.toNat) (ws.drop mid.toNat) (.slice (us.drop mid.toNat)) ∗
        live_place_inbounds T pLR.1 ⟨mid.toNat * elemSz.raw⟩ ∗
        live_place_inbounds T pLR.2 ⟨(xs.length - mid.toNat) * elemSz.raw⟩ ∗
        ((sliceHiTyRel H_T hsized).shrHiPlace γt q pLR.1 (xs.take mid.toNat) (ws.take mid.toNat) (.slice (us.take mid.toNat)) -∗
         (sliceHiTyRel H_T hsized).shrHiPlace γt q pLR.2 (xs.drop mid.toNat) (ws.drop mid.toNat) (.slice (us.drop mid.toNat)) -∗
         (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us)) ∗
        Ψ (xs.take mid.toNat, xs.drop mid.toNat))

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `<[T]>::split_at_mut(&mut [T], usize) -> (&mut [T], &mut [T])`. -/
noncomputable def sliceSplitAtMutLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (p_slice : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal) (mid : Usize64)
    (Ψ : ((List H_T.HiTy × List H_T.HiTy) ×
      (List H_T.HiTy → List H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF) :
    LFnSpec GF where
  Pre γt args :=
    let elemSz := sliceElemSz H_T hsized
    let refSlTy := Ty.Ptr (.Ref .Mutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)
    iprop(
      ⌜args = [(.Ptr p_slice.ptr, refSlTy), (.Int mid.val, .Int (IntType.usizeTy T))] ∧
        SliceAddrBounds T p_slice elemSz xs.length ∧
        p_slice.ptr.metadata = some (.ElementCount (Int.ofNat xs.length)) ∧
        p_slice.aligned = true⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs) ∗
      live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      wpWith (MSpecs γt) ⊤ TermPost (slice_split_at_mut_itree xs mid) Ψ)
  Post γt rv :=
    let elemSz := sliceElemSz H_T hsized
    let pLR := sliceSplitPlaces p_slice elemSz mid.toNat xs.length
    iprop(
      ∃ (_hm : mid.toNat ≤ xs.length) (vsL vsR : List LLBCVal),
        ⌜rv = .Tuple [.Ptr pLR.1.ptr, .Ptr pLR.2.ptr]⌝ ∗
        NaPool γt (↑unsyncN) ∗
        (sliceHiTyRel H_T hsized).ownHiPlace γt pLR.1 (xs.take mid.toNat) (.slice vsL) ∗
        (sliceHiTyRel H_T hsized).ownHiPlace γt pLR.2 (xs.drop mid.toNat) (.slice vsR) ∗
        live_place_inbounds T pLR.1 ⟨mid.toNat * elemSz.raw⟩ ∗
        live_place_inbounds T pLR.2 ⟨(xs.length - mid.toNat) * elemSz.raw⟩ ∗
        (∀ (xsL' xsR' : List H_T.HiTy) (vsL' vsR' : List LLBCVal),
          ⌜xsL'.length = mid.toNat ∧ xsR'.length = xs.length - mid.toNat⌝ -∗
          (sliceHiTyRel H_T hsized).ownHiPlace γt pLR.1 xsL' (.slice vsL') -∗
          (sliceHiTyRel H_T hsized).ownHiPlace γt pLR.2 xsR' (.slice vsR') -∗
          ∃ vs' : List LLBCVal,
            (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice (xsL' ++ xsR') (.slice vs')) ∗
        Ψ ((xs.take mid.toNat, xs.drop mid.toNat), fun l' r' =>
          if l'.length = mid.toNat ∧ r'.length = xs.length - mid.toNat then pure (l' ++ r') else TermE.term .Abort))

/-- Symbolic signature for `<[T]>::split_at<'a>(&'a [T], usize) -> (&'a [T], &'a [T])`. -/
def sliceSplitAtSig : SymFunSig where
  regions  := [.free 0]
  inputs   := [.ref (.free 0) (.slice (.typeVar 0)) .Shared, .scalar (.Integer (.Unsigned .Usize))]
  output   := .tuple [.ref (.free 0) (.slice (.typeVar 0)) .Shared, .ref (.free 0) (.slice (.typeVar 0)) .Shared]
  outlives := []

theorem sliceSplitAtSig_hasNonStaticMut : sliceSplitAtSig.hasNonStaticMutSignature = false := by
  have h_hm_tup : ∀ (R : List RegionVar) (a b : SymTy),
      (SymTy.tuple [a, b]).hasMutBorrowIn R = (a.hasMutBorrowIn R || b.hasMutBorrowIn R) := fun R a b => by
    rw [SymTy.hasMutBorrowIn.eq_def]; simp
  have h_hm_ref : ∀ (R : List RegionVar) (ρ : RegionVar) (inner : SymTy),
      (SymTy.ref ρ inner .Shared).hasMutBorrowIn R = inner.hasMutBorrowIn R := fun R ρ inner => by
    rw [SymTy.hasMutBorrowIn.eq_def]
  have h_hm_sl : ∀ (R : List RegionVar) (e : SymTy),
      (SymTy.slice e).hasMutBorrowIn R = e.hasMutBorrowIn R := fun R e => by
    rw [SymTy.hasMutBorrowIn.eq_def]
  have h_hm_tv : ∀ (R : List RegionVar) (v : TypeVarId),
      (SymTy.typeVar v).hasMutBorrowIn R = false := fun R v => by
    rw [SymTy.hasMutBorrowIn.eq_def]
  have h_hm_sc : ∀ (R : List RegionVar) (s : ScalarTy),
      (SymTy.scalar s).hasMutBorrowIn R = false := fun R s => by
    rw [SymTy.hasMutBorrowIn.eq_def]
  unfold SymFunSig.hasNonStaticMutSignature SymFunSig.activeRegions
  simp only [sliceSplitAtSig, List.any_cons, List.any_nil, Bool.or_false,
    h_hm_tup, h_hm_ref, h_hm_sl, h_hm_tv, h_hm_sc]
  decide

/-- Symbolic signature for `<[T]>::split_at_mut<'a>(&'a mut [T], usize) -> (&'a mut [T], &'a mut [T])`. -/
def sliceSplitAtMutSig : SymFunSig where
  regions  := [.free 0]
  inputs   := [.ref (.free 0) (.slice (.typeVar 0)) .Mut, .scalar (.Integer (.Unsigned .Usize))]
  output   := .tuple [.ref (.free 0) (.slice (.typeVar 0)) .Mut, .ref (.free 0) (.slice (.typeVar 0)) .Mut]
  outlives := []

theorem sliceSplitAtMutSig_hasNonStaticMut : sliceSplitAtMutSig.hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature sliceSplitAtMutSig
  simp only [SymFunSig.activeRegions, List.any_cons, List.any_nil, Bool.or_false]
  rw [SymTy.hasMutBorrowIn.eq_def]; simp

theorem sliceSplitAtMutSig_nestedInnerRegions : sliceSplitAtMutSig.nestedInnerRegions = [] := by
  have h_cn_tup : ∀ (ρ : RegionVar) (a b : SymTy),
      (SymTy.tuple [a, b]).collectNestedOuterRegions ρ =
        (a.collectNestedOuterRegions ρ ++ b.collectNestedOuterRegions ρ).eraseDups := fun ρ a b => by
    rw [SymTy.collectNestedOuterRegions.eq_def]; simp
  have h_cn_ref_sl :
      (SymTy.ref (.free 0) (.slice (.typeVar 0)) .Mut).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    simp [SymTy.collectNestedOuterRegions.eq_def]
  have h_cn_sc : ∀ (ρ : RegionVar) (s : ScalarTy),
      (SymTy.scalar s).collectNestedOuterRegions ρ = [] := fun ρ s => by
    rw [SymTy.collectNestedOuterRegions.eq_def]
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [show sliceSplitAtMutSig.activeRegions = [.free 0] from rfl]
  simp only [List.filter_cons, List.filter_nil, sliceSplitAtMutSig, List.flatMap_cons, List.flatMap_nil,
    h_cn_tup, h_cn_ref_sl, h_cn_sc, List.append_nil]
  decide

theorem sliceSplitAtMut_outlivesDagOrder :
    (inferSigSlots sliceSplitAtMutSig).outlivesDagOrder = [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]
  rw [show sliceSplitAtMutSig.activeRegions = [.free 0] from rfl]
  rw [show outlivesChildrenFor sliceSplitAtMutSig = fun _ => [] from by
    funext r; unfold outlivesChildrenFor sliceSplitAtMutSig; rfl]
  rfl

theorem sliceSplitAtMut_mainInSlotTys :
    mainInSlotTysAt (inferSigSlots sliceSplitAtMutSig) (.free 0) = [.slice (.typeVar 0), .slice (.typeVar 0)] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots sliceSplitAtMutSig).sig = sliceSplitAtMutSig from rfl]
  rw [show sliceSplitAtMutSig.nestedInnerRegions = [] from sliceSplitAtMutSig_nestedInnerRegions]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, sliceSplitAtMutSig]
  rw [SymTy.directMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]
  simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil]
  rw [SymTy.directMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]
  simp [SymTy.eraseSlotTy.eq_def]

theorem sliceSplitAtMut_mainOutSlotTys :
    mainOutSlotTysAt (inferSigSlots sliceSplitAtMutSig) (.free 0) = [.slice (.typeVar 0)] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots sliceSplitAtMutSig).sig = sliceSplitAtMutSig from rfl]
  rw [show sliceSplitAtMutSig.nestedInnerRegions = [] from sliceSplitAtMutSig_nestedInnerRegions]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
    List.append_nil, sliceSplitAtMutSig, List.flatMap_cons]
  rw [SymTy.directMutSlotTysAt.eq_def, SymTy.directMutSlotTysAt.eq_def,
    SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]
  simp [SymTy.eraseSlotTy.eq_def]

/-- Layer-1 polymorphic `ITree` model for `<[T]>::split_at(&[T], usize) -> (&[T], &[T])`. -/
noncomputable def sliceSplitAtPolyITreeModel {krate : Crate} (fd : FunDecl)
    (adtMap : AdtCarrierMap) (aliasFuel : Nat) (hnt : 0 < fd.generics.numTypes)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = sliceSplitAtSig) : PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals _ dicts a_args =>
    let pair : List (tyCarriers ⟨0, hnt⟩) × Usize64 :=
      cast (by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [sliceSplitAtSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
          mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt,
          slice_evalHiCarrier_usize_adt]) a_args
    cast (by
      dsimp only [ReturnAndBackTuple]; rw [hinf]; dsimp only
      rw [hsig, sliceSplitAtSig_hasNonStaticMut]
      simp only [Bool.false_eq_true, ↓reduceIte, sliceSplitAtSig]
      rw [slice_evalHiCarrier_tuple2_adt, mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
        mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt])
      (slice_split_at_itree (Eff := Eff) pair.1 pair.2)

/-- Layer-1 polymorphic `ITree` model for `<[T]>::split_at_mut(&mut [T], usize) -> (&mut [T], &mut [T])`. -/
noncomputable def sliceSplitAtMutPolyITreeModel {krate : Crate} (fd : FunDecl)
    (adtMap : AdtCarrierMap) (aliasFuel : Nat) (hnt : 0 < fd.generics.numTypes)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = sliceSplitAtMutSig) (hinfo_eq : info = inferSigSlots info.sig) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals _ dicts a_args =>
    let pair : List (tyCarriers ⟨0, hnt⟩) × Usize64 :=
      cast (by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [sliceSplitAtMutSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
          mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt,
          slice_evalHiCarrier_usize_adt]) a_args
    cast (by
      simp only [ReturnAndBackTuple, hinf]; rw [hinfo_eq, hsig]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if sliceSplitAtMutSig.hasNonStaticMutSignature then
            evalHiCarrier krate fd tyCarriers constVals dicts sliceSplitAtMutSig.output adtMap ×
            BackClosureTuple Eff krate fd tyCarriers constVals dicts (inferSigSlots sliceSplitAtMutSig) adtMap
          else evalHiCarrier krate fd tyCarriers constVals dicts sliceSplitAtMutSig.output adtMap)
      rw [sliceSplitAtMutSig_hasNonStaticMut]; dsimp only [↓reduceIte, BackClosureTuple]
      rw [sliceSplitAtMut_outlivesDagOrder]; dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots sliceSplitAtMutSig).sig.nestedInnerRegions = [] from sliceSplitAtMutSig_nestedInnerRegions]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [sliceSplitAtMut_mainInSlotTys, sliceSplitAtMut_mainOutSlotTys]
      simp [sliceSplitAtMutSig, rightProdType, slice_evalHiCarrier_tuple2_adt, mem_evalHiCarrier_ref_adt,
        slice_evalHiCarrier_slice_adt, mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt])
      ((slice_split_at_mut_itree (Eff := Eff) pair.1 pair.2).bind fun (lr, bk) =>
        pure (lr, fun (p : List (tyCarriers ⟨0, hnt⟩) × List (tyCarriers ⟨0, hnt⟩)) => bk p.1 p.2))

/-- Lift `sliceSplitAtLFnSpec` cleanly into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem sliceSplitAt_aeneasPolyFnSpec_of_core
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = sliceSplitAtSig) (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hSliceInb : ∀ p, PlaceInboundsFor (sliceHiTyRel H_T hsized) p ⊢@{IProp GF}
      SlicePlaceInboundsFor (sliceElemSz H_T hsized) p)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function) (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (q : Qp) (p_slice : MrPlace) (xs : List H_T.HiTy) (ws : List H_T.ShrWit)
        (us : List LLBCVal) (mid : Usize64) (Ψ : List H_T.HiTy × List H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func (sliceSplitAtLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us mid Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (sliceSplitAtPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig) binds hadt opaqueSpec) := by
  have hnoMut : info.sig.hasNonStaticMutSignature = false := by rw [hsig]; exact sliceSplitAtSig_hasNonStaticMut
  have hsigIn : info.sig.inputs = [.ref (.free 0) (.slice (.typeVar 0)) .Shared, .scalar (.Integer (.Unsigned .Usize))] := by
    rw [hsig]; rfl
  have hsigOut : info.sig.output = .tuple [.ref (.free 0) (.slice (.typeVar 0)) .Shared,
      .ref (.free 0) (.slice (.typeVar 0)) .Shared] := by rw [hsig]; rfl
  have hact : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hres_sl : hvalid.env.resolve? (.slice (.typeVar 0)) = some (sliceHiTyRel H_T hsized) :=
    resolveSymHiTyRel?_slice_typeVar0 hvalid.env hres_T hsized
  have hb_sl : (SymTy.slice (.typeVar 0)).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTy.hasBorrows.eq_def]
  have hsz_u := sliceUsize_validSize pc
  have hal_u := sliceUsize_align? hptr8
  have hres_u := resolveSymHiTyRel?_usize hptr8 hvalid.env
  have hb_u : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_2 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref (.free 0) (.slice (.typeVar 0)) .Shared) (.scalar (.Integer (.Unsigned .Usize))) hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %mv1, %ty1, %hargs_eq, %hpop_ok, Hhd, Htl⟩
  subst hargs_eq
  cases hpop : popCallShrBind binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (slice_ownCallValCore_ref_shr_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.slice (.typeVar 0)) _ mv0 ty0 binds.toCursor cur₁ hb_sl hpop) $$ Hhd with %hf
      exact False.elim hf
    | some b =>
      icases (slice_ownCallValCore_ref_shr_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.slice (.typeVar 0)) _ mv0 ty0 binds.toCursor cur₁ b hb_sl hpop hres_sl) $$ Hhd with
        ⟨%hH, %⟨hmv0, hty0, hal_b, _, hrel_sl⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
      subst hmv0; subst hty0
      have hstep1 :
          popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) (.slice (.typeVar 0)) .Shared)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared) ×
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).1 binds.toCursor = (true, cur₁) := by
        rw [popCallValBindsVal_ref_shr_borrowFree _ _ _ _ _ _ _ _ hb_sl, hpop]; rfl
      obtain ⟨hshr_eq, hcomp_eq⟩ := slice_popCallShrBind_2arg_eq binds hstep1 hpop hpop_ok
      irevert Htl; rw [hstep1, mem_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ _ _ hb_u]; iintro Htl
      icases (mem_ownBorrowFreeArg_elim hvalid.env hvalid.ctx hvalid.bridge γt
          (.scalar (.Integer (.Unsigned .Usize))) _ mv1 ty1 hres_u) $$ Htl with
        ⟨%mid_raw, %⟨hty1, hrel_mid⟩, Hown_mid⟩
      subst hty1
      icases (uScalarHiTyRel_usize_hiOwnVal_iff (sliceUsizeAl T) hsz_u hal_u γt mid_raw mv1).mp $$ Hown_mid with ⟨%hmv1, _⟩
      subst hmv1
      let a_hi_sl : List H_T.HiTy := cast (congrArg HiTyRel.HiTy hH) b.a_hi
      let w_sl : List H_T.ShrWit := cast (congrArg HiTyRel.ShrWit hH) b.w
      icases (slice_shrHiPlace_congr_H_slice H_T hsized hH γt b.q b.place b.a_hi b.w b.u) $$ Hshr_b with Hshr_b'
      icases (sliceShrHiPlace_val_eq_slice H_T hsized γt b.q b.place a_hi_sl w_sl b.u) $$ Hshr_b' with ⟨%us_b, %hu_b, Hshr_b'⟩
      icases slice_shrHiPlace_pure_meta H_T hsized γt b.q b.place a_hi_sl w_sl us_b $$ Hshr_b' with ⟨%⟨_, _, hsp_b⟩, Hshr_b'⟩
      have hinb_conv : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF} SlicePlaceInboundsFor (sliceElemSz H_T hsized) b.place :=
        (by rw [hH] : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF} PlaceInboundsFor (sliceHiTyRel H_T hsized) b.place).trans
          (hSliceInb b.place)
      icases hinb_conv $$ Hinb_b with #Hinb_sl
      icases slicePlaceInboundsFor_elim (sliceElemSz H_T hsized) b.place a_hi_sl.length hsp_b.1 $$ Hinb_sl with ⟨#Hinb_sz, %haddr_b⟩
      have h_adt_pair :
          ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64) := by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [sliceSplitAtSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
          mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt,
          slice_evalHiCarrier_usize_adt]
      let pair_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64 :=
        cast h_adt_pair (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      obtain ⟨h_p1_eq, hmid_eq⟩ := slice_pair_cast_unpack hvalid hinf hnt hadt (.slice (.typeVar 0)) .Shared hsigIn
        (by rw [slice_evalHiCarrier_slice_adt, mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt])
        (by rw [hvalid.ctx.carrier_slice]) hsz_u hal_u hres_u binds mid_raw hrel_mid h_adt_pair
      have hrel_sl' : hvalid.bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized) hres_sl
          (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared) ×
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).1) a_hi_sl := by
        have h_rec_heq : ∀ {H₁ H₂ : HiTyRel T GF Eff pc} (h : H₁ = H₂) (a : H₁.HiTy), HEq (h ▸ a) a := fun h a => by subst h; rfl
        have h_eq : @Eq ((sliceHiTyRel H_T hsized).HiTy) (hH ▸ b.a_hi) a_hi_sl :=
          eq_of_heq ((h_rec_heq hH b.a_hi).trans (cast_heq _ _).symm)
        exact (congrArg (hvalid.bridge.rel _ _ hres_sl _) h_eq).mp hrel_sl
      have hrel_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T)
          (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1) a_hi_sl := by
        rw [h_p1_eq]; exact (hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl _ _).mp hrel_sl'
      have hlen_l1 : pair_l1.1.length = a_hi_sl.length :=
        (list_forall2_cast_left _ (mem_carrier_typeVar hvalid.ctx hnt).symm pair_l1.1 a_hi_sl hrel_f2).1
      let mid64 : Usize64 := cast (congrArg (fun k => UScalar k .Usize) hvalid.bridge.hptr64) mid_raw
      rcases hargs_fn with ⟨a0, a1, hfloc_eq⟩
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      rcases arg_ptrs with _ | ⟨ap0, _ | ⟨ap1, _ | _⟩⟩ <;> simp at hlen_ap
      irevert Hargs; rw [hfloc_eq, slice_arg_eq_mr_usize hvalid.bridge.hptr64 mid_raw, ← hfloc_eq]; iintro Hargs
      iapply threadWP_fupd
      have h_ty_it :
          (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) =
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) := by
        rw [hnoMut, hsigOut]
        have h_prod : ∀ {A₁ A₂ B₁ B₂ : Type}, A₁ = B₁ → A₂ = B₂ → (A₁ × A₂) = (B₁ × B₂) := by
          intro _ _ _ _ h1 h2; subst h1; subst h2; rfl
        exact (h_prod
          ((congrArg List (mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt).symm).trans
            (slice_evalHiCarrier_slice_adt _ _ _ _ _).symm)
          ((congrArg List (mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt).symm).trans
            (slice_evalHiCarrier_slice_adt _ _ _ _ _).symm)).trans
          (by
            have h1 := (slice_evalHiCarrier_tuple2_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap
              (.ref (.free 0) (.slice (.typeVar 0)) .Shared) (.ref (.free 0) (.slice (.typeVar 0)) .Shared)).symm
            rw [mem_evalHiCarrier_ref_adt] at h1
            exact h1.trans (congrFun (mem_carrier_adtMap_eq hvalid hadt)
              (.tuple [.ref (.free 0) (.slice (.typeVar 0)) .Shared, .ref (.free 0) (.slice (.typeVar 0)) .Shared])))
      by_cases hm : mid64.toNat ≤ a_hi_sl.length
      · have hm_l1 : pair_l1.2.toNat ≤ pair_l1.1.length := by rw [← hmid_eq, hlen_l1]; exact hm
        let a_out0 : hvalid.ctx.carrier info.sig.output := cast (by rw [hnoMut] at h_ty_it; exact h_ty_it)
          (pair_l1.1.take pair_l1.2.toNat, pair_l1.1.drop pair_l1.2.toNat)
        let res_val :
            (if info.sig.hasNonStaticMutSignature then
              hvalid.ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
            else hvalid.ctx.carrier info.sig.output) := cast (by simp [hnoMut]) a_out0
        have hit_eq :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (sliceSplitAtPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) = pure res_val := by
          unfold sliceSplitAtPolyITreeModel slice_split_at_itree
          have h_eq_pl :
              (cast _ (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
                List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64) = pair_l1 := rfl
          dsimp only; rw [h_eq_pl]; simp only [hm_l1, ↓reduceIte, cast_cast]
          refine slice_cast_itree_pure _ h_ty_it _ res_val ?_
          dsimp only [res_val, a_out0]
          exact (cast_heq _ _).symm.trans (cast_heq _ _).symm
        irevert Hwp; dsimp only; rw [hit_eq, wpWith_pure]; iintro Hwp
        imod Hwp with Hψ; imodintro
        ihave Hsa_wp := Hcore $$ %b.q %b.place %a_hi_sl %w_sl %us_b %mid64
          %(fun p => iprop(⌜p = (a_hi_sl.take mid64.toNat, a_hi_sl.drop mid64.toNat)⌝ ∗ binds.Ψ res_val))
        iapply Hsa_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([ap0, ap1])
          %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)),
             (.Int mid64.val, .Int (IntType.usizeTy T))])
          %callee_ret_ty [] [Hshr_b' Hpool_u Hψ Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · unfold sliceSplitAtLFnSpec
            isplitr; · ipureintro; exact ⟨rfl, haddr_b, hsp_b.1, hsp_b.2.1⟩
            isplitl [Hpool_u]; · iexact Hpool_u
            isplitl [Hshr_b']; · iexact Hshr_b'
            isplitr; · iexact Hinb_sz
            rw [slice_split_at_itree_eq_pure a_hi_sl mid64 hm, wpWith_pure]
            imodintro; isplitr; · ipureintro; rfl
            iexact Hψ
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
          iunfold sliceSplitAtLFnSpec at Hpost
          icases Hpost with ⟨%hm', %hrv, Hpool_u', HshrL, HshrR, #HinbL, #HinbR, Hwand, _, Hψ⟩
          iapply threadWP_fupd
          let pLR := sliceSplitPlaces b.place (sliceElemSz H_T hsized) mid64.toNat a_hi_sl.length
          imod (loanAddrTok_alloc pLR.1) with ⟨%ℓL, #HaddrL⟩
          imod (loanAddrTok_alloc pLR.2) with ⟨%ℓR, #HaddrR⟩
          imodintro
          let bL : ShrPlaceBind T GF Eff pc :=
            { innerTy := .slice (.typeVar 0), H_in := sliceHiTyRel H_T hsized,
              place := pLR.1, loan := ℓL, q := b.q, a_hi := a_hi_sl.take mid64.toNat,
              w := w_sl.take mid64.toNat, u := .slice (us_b.take mid64.toNat) }
          let bR : ShrPlaceBind T GF Eff pc :=
            { innerTy := .slice (.typeVar 0), H_in := sliceHiTyRel H_T hsized,
              place := pLR.2, loan := ℓR, q := b.q, a_hi := a_hi_sl.drop mid64.toNat,
              w := w_sl.drop mid64.toNat, u := .slice (us_b.drop mid64.toNat) }
          let retCur : CallBindCursor T GF Eff pc := { shrBinds := fun r => if r == .free 0 then [bL, bR] else [] }
          iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' HshrL HshrR Hwand Hpool'] Hpts
          · ipureintro; exact hjmp
          · isplitr [Hpool']
            · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
              iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
              isplitl [Hψ]; · iexact Hψ
              isplitl [Hpool_u']; · iexact Hpool_u'
              dsimp only [res_val]; rw [slice_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ _ _ hnoMut]
              isplitl [HshrL HshrR]
              · have h_comp_sl :
                    List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) =
                      hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared) := by
                  rw [hvalid.ctx.carrier_ref, hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt]
                have h_ty_tup_eq :
                    (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) =
                      (hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared) ×
                       hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared)) := by
                  rw [h_comp_sl]
                have h_tup_c := mem_cast_prod_compat
                  (rfl : (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) =
                      (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))
                  h_ty_tup_eq h_comp_sl h_comp_sl
                  (pair_l1.1.take pair_l1.2.toNat, pair_l1.1.drop pair_l1.2.toNat)
                have h_a_out_eq :
                    (cast (by rw [hsigOut, hvalid.ctx.carrier_tuple]; rfl :
                        hvalid.ctx.carrier info.sig.output =
                          (hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared) ×
                           hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared))) a_out0) =
                    cast h_ty_tup_eq
                      (pair_l1.1.take pair_l1.2.toNat, pair_l1.1.drop pair_l1.2.toNat) := by
                  dsimp only [a_out0]; rw [cast_cast]
                have h_map_take : ∀ {A B : Type} (h : A = B) (l : List A) (n : Nat),
                    cast (congrArg List h) (l.take n) = (cast (congrArg List h) l).take n := fun h l n => by subst h; rfl
                have h_map_drop : ∀ {A B : Type} (h : A = B) (l : List A) (n : Nat),
                    cast (congrArg List h) (l.drop n) = (cast (congrArg List h) l).drop n := fun h l n => by subst h; rfl
                have h_take_eq :
                    cast (hvalid.ctx.carrier_slice (.typeVar 0))
                      (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
                        (cast (hvalid.ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Shared,
                            .ref (.free 0) (.slice (.typeVar 0)) .Shared]) (cast (by rw [hsigOut]) a_out0)).1) =
                    (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1).take mid64.toNat := by
                  have h1 := h_tup_c.1
                  have he1 : HEq
                      (cast (hvalid.ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Shared,
                          .ref (.free 0) (.slice (.typeVar 0)) .Shared]) (cast (by rw [hsigOut]) a_out0)).1
                      (cast (by rw [hsigOut, hvalid.ctx.carrier_tuple]; rfl :
                        hvalid.ctx.carrier info.sig.output =
                          (hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared) ×
                           hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared))) a_out0).1 := by
                    congr 1; apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                  rw [h_a_out_eq] at he1
                  have h_eq1 :
                      cast (hvalid.ctx.carrier_slice (.typeVar 0))
                        (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
                          (cast (hvalid.ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Shared,
                              .ref (.free 0) (.slice (.typeVar 0)) .Shared]) (cast (by rw [hsigOut]) a_out0)).1) =
                      cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) (pair_l1.1.take pair_l1.2.toNat) :=
                    eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (he1.trans ((heq_of_eq h1.symm).trans ((cast_heq h_comp_sl _).trans (cast_heq _ _).symm)))))
                  rw [h_eq1, h_map_take (mem_carrier_typeVar hvalid.ctx hnt).symm pair_l1.1 pair_l1.2.toNat]
                  exact congrArg (List.take · _) (congrArg UScalar.toNat hmid_eq.symm)
                have h_drop_eq :
                    cast (hvalid.ctx.carrier_slice (.typeVar 0))
                      (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
                        (cast (hvalid.ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Shared,
                            .ref (.free 0) (.slice (.typeVar 0)) .Shared]) (cast (by rw [hsigOut]) a_out0)).2) =
                    (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1).drop mid64.toNat := by
                  have h2 := h_tup_c.2
                  have he2 : HEq
                      (cast (hvalid.ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Shared,
                          .ref (.free 0) (.slice (.typeVar 0)) .Shared]) (cast (by rw [hsigOut]) a_out0)).2
                      (cast (by rw [hsigOut, hvalid.ctx.carrier_tuple]; rfl :
                        hvalid.ctx.carrier info.sig.output =
                          (hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared) ×
                           hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared))) a_out0).2 := by
                    congr 1; apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                  rw [h_a_out_eq] at he2
                  have h_eq2 :
                      cast (hvalid.ctx.carrier_slice (.typeVar 0))
                        (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
                          (cast (hvalid.ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Shared,
                              .ref (.free 0) (.slice (.typeVar 0)) .Shared]) (cast (by rw [hsigOut]) a_out0)).2) =
                      cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) (pair_l1.1.drop pair_l1.2.toNat) :=
                    eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (he2.trans ((heq_of_eq h2.symm).trans ((cast_heq h_comp_sl _).trans (cast_heq _ _).symm)))))
                  rw [h_eq2, h_map_drop (mem_carrier_typeVar hvalid.ctx hnt).symm pair_l1.1 pair_l1.2.toNat]
                  exact congrArg (List.drop · _) (congrArg UScalar.toNat hmid_eq.symm)
                have hrelL : hvalid.bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized) hres_sl
                    (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
                      (cast (hvalid.ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Shared,
                          .ref (.free 0) (.slice (.typeVar 0)) .Shared]) (cast (by rw [hsigOut]) a_out0)).1)
                    (a_hi_sl.take mid64.toNat) := by
                  rw [hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl, h_take_eq]
                  exact forall2_rel_take hrel_f2 mid64.toNat
                have hrelR : hvalid.bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized) hres_sl
                    (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
                      (cast (hvalid.ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Shared,
                          .ref (.free 0) (.slice (.typeVar 0)) .Shared]) (cast (by rw [hsigOut]) a_out0)).2)
                    (a_hi_sl.drop mid64.toNat) := by
                  rw [hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl, h_drop_eq]
                  exact forall2_rel_drop hrel_f2 mid64.toNat
                iapply (slice_ownCallRet_tuple2_shr_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt info a_out0 rv bL bR H_T hsized hres_sl hsigOut ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hrv
                  hal_b hal_b (a_hi_sl.take mid64.toNat) (a_hi_sl.drop mid64.toNat) hrelL hrelR rfl rfl)
                isplitr; · iexact HaddrL
                isplitl [HshrL]; · iexact HshrL
                isplitr
                · iapply (placeInboundsFor_sliceSplitPlaces_fst H_T hsized haddr_b hsp_b.2.2.1 hm); iexact HinbL
                isplitr; · iexact HaddrR
                isplitl [HshrR]; · iexact HshrR
                iapply (placeInboundsFor_sliceSplitPlaces_snd H_T hsized haddr_b hsp_b.2.2.1 hm); iexact HinbR
              · iapply (ShrReturnWands_of_noCompound binds retCur γt (by
                  intro ρ hρ; rw [hact, List.mem_singleton] at hρ; subst hρ; exact hcomp_eq))
                rw [hact]
                iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                iintro Hlist
                have hlist_ret : retCur.shrBinds (.free 0) = [bL, bR] := by simp [retCur]
                rw [hlist_ret, hshr_eq]
                iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨⟨_, Hshr_L'⟩, Hrest⟩
                icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).mp $$ Hrest with ⟨_, Hshr_R'⟩
                isplitr; · iexact Haddr_b
                have hshr_back_conv :
                    (sliceHiTyRel H_T hsized).shrHiPlace γt b.q b.place a_hi_sl w_sl (.slice us_b) ⊢@{IProp GF}
                      b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
                  rw [hu_b]
                  exact slice_shrHiPlace_congr_H_slice_symm H_T hsized hH γt b.q b.place b.a_hi b.w (.slice us_b)
                iapply hshr_back_conv
                iapply Hwand $$ Hshr_L' Hshr_R'
            · iexact Hpool'
      · have hm_l1 : ¬ (pair_l1.2.toNat ≤ pair_l1.1.length) := by rw [← hmid_eq, hlen_l1]; exact hm
        have hit_ab :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (sliceSplitAtPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) = TermE.term .Abort := by
          unfold sliceSplitAtPolyITreeModel slice_split_at_itree
          have h_eq_pl :
              (cast _ (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
                List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64) = pair_l1 := rfl
          dsimp only; rw [h_eq_pl]; simp only [hm_l1, ↓reduceIte, cast_cast]
          exact slice_cast_itree_abort _ h_ty_it
        irevert Hwp; dsimp only; rw [hit_ab, wpWith_term_eq]; iintro Hterm
        imod Hterm with Hterm; imodintro
        have Hwp_ab_lem : TermPost .Abort ⊢@{IProp GF}
            wpWith (MSpecs γt) ⊤ TermPost (slice_split_at_itree (Eff := Eff) a_hi_sl mid64)
              (fun _ => iprop(⌜False⌝)) := by
          rw [slice_split_at_itree_eq_abort a_hi_sl mid64 (Nat.lt_of_not_le hm), wpWith_term_eq]
          iintro Ht; imodintro; iexact Ht
        ihave Hwp_ab := Hwp_ab_lem $$ Hterm
        ihave Hsa_wp := Hcore $$ %b.q %b.place %a_hi_sl %w_sl %us_b %mid64 %(fun _ => iprop(⌜False⌝))
        iapply Hsa_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([ap0, ap1])
          %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)),
             (.Int mid64.val, .Int (IntType.usizeTy T))])
          %callee_ret_ty [] [Hshr_b' Hpool_u Hwp_ab Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · unfold sliceSplitAtLFnSpec
            isplitr; · ipureintro; exact ⟨rfl, haddr_b, hsp_b.1, hsp_b.2.1⟩
            isplitl [Hpool_u]; · iexact Hpool_u
            isplitl [Hshr_b']; · iexact Hshr_b'
            isplitr; · iexact Hinb_sz
            iexact Hwp_ab
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, _⟩ _
          irevert Hpost; dsimp only [sliceSplitAtLFnSpec]
          iintro ⟨%_, %_, _, _, _, _, _, _, %hf⟩
          exact False.elim hf

/-- Canonical `ExternFunCharon` builder for `<[T]>::split_at` parameterized on `hSliceInb`. -/
noncomputable def mkSliceSplitAtExternFunCharon
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat) (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = sliceSplitAtSig) (hnt : 0 < fd.generics.numTypes)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (fnName : FnName) (mfn : MiniRust.Function)
          (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (q : Qp) (p_slice : MrPlace) (xs : List H_T.HiTy) (ws : List H_T.ShrWit)
          (us : List LLBCVal) (mid : Usize64) (Ψ : List H_T.HiTy × List H_T.HiTy → IProp GF),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T⌝ -∗
          lfn_wp pc TermPost mfn (sliceSplitAtLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us mid Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (_hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        ∃ (H_T : HiTyRel T GF Eff pc) (_hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (a0 a1 : LocalName),
          hvalid.env.resolve? (.typeVar 0) = some H_T ∧
          mfn.args = [a0, a1]) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel := sliceSplitAtPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_T, hsized, a0, a1, hres_T, hargs_fn⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (sliceSplitAt_aeneasPolyFnSpec_of_core hptr8 MSpecs TermPost hvalid info hinf hsig hnt hadt
      hres_T hsized (placeInboundsFor_slice_to_slicePlaceInboundsFor H_T hsized)
      binds mfn ⟨a0, a1, hargs_fn⟩ fnEnv.opaqueSpec)
    iintro %q %p_slice %xs %ws %us %mid %Ψ
    ihave Hc := hCore $$ [Hsglob Hspecs]
    · isplitr; · iexact Hsglob
      iexact Hspecs
    iapply Hc $$ %hvalid %hinst %fnName %mfn %H_T %hsized %q %p_slice %xs %ws %us %mid %Ψ []
    ipureintro; exact ⟨hkey, hfn, hres_T⟩

/-- Lift `sliceSplitAtMutLFnSpec` cleanly into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem sliceSplitAtMut_aeneasPolyFnSpec_of_core
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = sliceSplitAtMutSig) (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes) (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hSliceInb : ∀ p, PlaceInboundsFor (sliceHiTyRel H_T hsized) p ⊢@{IProp GF}
      SlicePlaceInboundsFor (sliceElemSz H_T hsized) p)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function) (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_slice : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal) (mid : Usize64)
        (Ψ : ((List H_T.HiTy × List H_T.HiTy) ×
          (List H_T.HiTy → List H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF),
      lfn_wp pc TermPost func (sliceSplitAtMutLFnSpec MSpecs TermPost H_T hsized p_slice xs vs mid Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (sliceSplitAtMutPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig hinfo_eq)
          binds hadt opaqueSpec) := by
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by rw [hsig]; exact sliceSplitAtMutSig_hasNonStaticMut
  have hact : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by rw [hinfo_eq, hsig]; exact sliceSplitAtMut_outlivesDagOrder
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]; change sliceSplitAtMutSig.nestedInnerRegions.contains (.free 0) = false
    rw [sliceSplitAtMutSig_nestedInnerRegions]; rfl
  have hsigIn : info.sig.inputs = [.ref (.free 0) (.slice (.typeVar 0)) .Mut, .scalar (.Integer (.Unsigned .Usize))] := by
    rw [hsig]; rfl
  have hsigOut : info.sig.output = .tuple [.ref (.free 0) (.slice (.typeVar 0)) .Mut,
      .ref (.free 0) (.slice (.typeVar 0)) .Mut] := by rw [hsig]; rfl
  have hres_sl : hvalid.env.resolve? (.slice (.typeVar 0)) = some (sliceHiTyRel H_T hsized) :=
    resolveSymHiTyRel?_slice_typeVar0 hvalid.env hres_T hsized
  have hb_sl : (SymTy.slice (.typeVar 0)).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTy.hasBorrows.eq_def]
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  have hsz_u := sliceUsize_validSize pc
  have hal_u := sliceUsize_align? hptr8
  have hres_u := resolveSymHiTyRel?_usize hptr8 hvalid.env
  have hb_u : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_2 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref (.free 0) (.slice (.typeVar 0)) .Mut) (.scalar (.Integer (.Unsigned .Usize))) hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %mv1, %ty1, %hargs_eq, %hpop_ok, Hhd, Htl⟩
  subst hargs_eq
  cases hpop : popCallMutBind false binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (mem_ownCallValCore_ref_mut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.slice (.typeVar 0)) _ mv0 ty0 binds.toCursor cur₁ hne0 hb_sl hpop) $$ Hhd with %hf
      exact False.elim hf
    | some b =>
      icases (mem_ownCallValCore_ref_mut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.slice (.typeVar 0)) _ mv0 ty0 binds.toCursor cur₁ b hne0 hb_sl hpop hres_sl) $$ Hhd with
        ⟨%v_b, %a_hi_sl, %⟨hmv0, hty0, hal_b, her_b, hb_nb, hH, hrel_sl⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv0; subst hty0
      have hstep1 :
          popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) (.slice (.typeVar 0)) .Mut)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut) ×
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).1 binds.toCursor = (true, cur₁) := by
        rw [popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne0 hb_sl, hpop]
      obtain ⟨hmut_eq, hnest_eq, hshr_eq, hcomp_eq, hproj_eq, hnest_proj_eq⟩ :=
        slice_popCallMutBind_2arg_eq binds hstep1 hpop hpop_ok
      irevert Htl; rw [hstep1, mem_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ _ _ hb_u]; iintro Htl
      icases (mem_ownBorrowFreeArg_elim hvalid.env hvalid.ctx hvalid.bridge γt
          (.scalar (.Integer (.Unsigned .Usize))) _ mv1 ty1 hres_u) $$ Htl with
        ⟨%mid_raw, %⟨hty1, hrel_mid⟩, Hown_mid⟩
      subst hty1
      icases (uScalarHiTyRel_usize_hiOwnVal_iff (sliceUsizeAl T) hsz_u hal_u γt mid_raw mv1).mp $$ Hown_mid with ⟨%hmv1, _⟩
      subst hmv1
      let a_hi_list : List H_T.HiTy := a_hi_sl
      have hinb_conv : PlaceInboundsFor (sliceHiTyRel H_T hsized) b.place ⊢@{IProp GF}
          SlicePlaceInboundsFor (sliceElemSz H_T hsized) b.place := hSliceInb b.place
      icases hinb_conv $$ Hinb_b with #Hinb_sl
      icases (sliceOwnHiPlace_val_eq_slice H_T hsized γt b.place a_hi_list v_b) $$ Hown_b with ⟨%vs_b, %hv_b, Hown_b'⟩
      icases slice_ownHiPlace_pure_meta H_T hsized γt b.place a_hi_list vs_b $$ Hown_b' with ⟨%⟨hvlen, hsp_b⟩, Hown_b'⟩
      icases slicePlaceInboundsFor_elim (sliceElemSz H_T hsized) b.place a_hi_list.length (hvlen ▸ hsp_b.1) $$ Hinb_sl with
        ⟨#Hinb_sz, %haddr_b⟩
      have h_adt_pair :
          ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64) := by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [sliceSplitAtMutSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
          mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt,
          slice_evalHiCarrier_usize_adt]
      let pair_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64 :=
        cast h_adt_pair (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      obtain ⟨h_p1_eq, hmid_eq⟩ := slice_pair_cast_unpack hvalid hinf hnt hadt (.slice (.typeVar 0)) .Mut hsigIn
        (by rw [slice_evalHiCarrier_slice_adt, mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt])
        (by rw [hvalid.ctx.carrier_slice]) hsz_u hal_u hres_u binds mid_raw hrel_mid h_adt_pair
      have hrel_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T)
          (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1) a_hi_list := by
        rw [h_p1_eq]; exact (hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl _ a_hi_sl).mp hrel_sl
      have hlen_l1 : pair_l1.1.length = a_hi_list.length :=
        (list_forall2_cast_left _ (mem_carrier_typeVar hvalid.ctx hnt).symm pair_l1.1 a_hi_list hrel_f2).1
      let mid64 : Usize64 := cast (congrArg (fun k => UScalar k .Usize) hvalid.bridge.hptr64) mid_raw
      rcases hargs_fn with ⟨a0, a1, hfloc_eq⟩
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      rcases arg_ptrs with _ | ⟨ap0, _ | ⟨ap1, _ | _⟩⟩ <;> simp at hlen_ap
      irevert Hargs; rw [hfloc_eq, slice_arg_eq_mr_usize hvalid.bridge.hptr64 mid_raw, ← hfloc_eq]; iintro Hargs
      iapply threadWP_fupd
      have h_out_eq :
          (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) =
          hvalid.ctx.carrier info.sig.output := by
        rw [hsigOut]
        have h_prod : ∀ {A₁ A₂ B₁ B₂ : Type}, A₁ = B₁ → A₂ = B₂ → (A₁ × A₂) = (B₁ × B₂) := by
          intro _ _ _ _ h1 h2; subst h1; subst h2; rfl
        exact (h_prod
          ((congrArg List (mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt).symm).trans
            (slice_evalHiCarrier_slice_adt _ _ _ _ _).symm)
          ((congrArg List (mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt).symm).trans
            (slice_evalHiCarrier_slice_adt _ _ _ _ _).symm)).trans
          (by
            have h1 := (slice_evalHiCarrier_tuple2_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap
              (.ref (.free 0) (.slice (.typeVar 0)) .Mut) (.ref (.free 0) (.slice (.typeVar 0)) .Mut)).symm
            rw [mem_evalHiCarrier_ref_adt] at h1
            exact h1.trans (congrFun (mem_carrier_adtMap_eq hvalid hadt)
              (.tuple [.ref (.free 0) (.slice (.typeVar 0)) .Mut, .ref (.free 0) (.slice (.typeVar 0)) .Mut])))
      have h_bk_eq :
          ((List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) →
            _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))) =
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by
        rw [hinfo_eq, show info.sig = sliceSplitAtMutSig from hsig]
        dsimp only [BackClosureTuple]; rw [sliceSplitAtMut_outlivesDagOrder]
        dsimp only [List.map, rightProdType, BackRegionClosure]
        rw [show (inferSigSlots sliceSplitAtMutSig).sig.nestedInnerRegions = [] from sliceSplitAtMutSig_nestedInnerRegions]
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
        rw [sliceSplitAtMut_mainInSlotTys, sliceSplitAtMut_mainOutSlotTys, hadt]
        simp [rightProdType, slice_evalHiCarrier_slice_adt, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt]
      by_cases hm : mid64.toNat ≤ a_hi_list.length
      · have hm_l1 : pair_l1.2.toNat ≤ pair_l1.1.length := by rw [← hmid_eq, hlen_l1]; exact hm
        let a_out0 : hvalid.ctx.carrier info.sig.output :=
          cast h_out_eq (pair_l1.1.take pair_l1.2.toNat, pair_l1.1.drop pair_l1.2.toNat)
        let bk_fn : (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) →
            _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) :=
          fun lr => if lr.1.length = pair_l1.2.toNat ∧ lr.2.length = pair_l1.1.length - pair_l1.2.toNat then
            pure (lr.1 ++ lr.2) else TermE.term .Abort
        let bk_raw : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap :=
          cast h_bk_eq bk_fn
        let res_val :
            (if info.sig.hasNonStaticMutSignature then
              hvalid.ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
            else hvalid.ctx.carrier info.sig.output) := cast (by simp [hmut_true]) (a_out0, bk_raw)
        have hit_eq :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (sliceSplitAtMutPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig hinfo_eq
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) = pure res_val := by
          unfold sliceSplitAtMutPolyITreeModel slice_split_at_mut_itree
          have h_eq_pl :
              (cast _ (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
                List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64) = pair_l1 := rfl
          dsimp only; rw [h_eq_pl]; simp only [hm_l1, ↓reduceIte]; rw [mem_itree_pure_bind, cast_cast]
          exact mem_cast_itree_pair_eq _ h_out_eq h_bk_eq (by simp [hmut_true]) _ _ a_out0 bk_raw rfl rfl
        irevert Hwp; dsimp only; rw [hit_eq, wpWith_pure]; iintro Hwp
        imod Hwp with Hψ; imodintro
        ihave Hsa_wp := Hcore $$ %b.place %a_hi_list %vs_b %mid64
          %(fun p => iprop(⌜p.1 = (a_hi_list.take mid64.toNat, a_hi_list.drop mid64.toNat)⌝ ∗ binds.Ψ res_val))
        iapply Hsa_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([ap0, ap1])
          %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)),
             (.Int mid64.val, .Int (IntType.usizeTy T))])
          %callee_ret_ty [] [Hown_b' Hpool_u Hψ Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · unfold sliceSplitAtMutLFnSpec
            isplitr; · ipureintro; exact ⟨rfl, haddr_b, hvlen ▸ hsp_b.1, hsp_b.2.1⟩
            isplitl [Hpool_u]; · iexact Hpool_u
            isplitl [Hown_b']; · iexact Hown_b'
            isplitr; · iexact Hinb_sz
            rw [slice_split_at_mut_itree_eq_pure a_hi_list mid64 hm, wpWith_pure]
            imodintro; isplitr; · ipureintro; rfl
            iexact Hψ
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
          iunfold sliceSplitAtMutLFnSpec at Hpost
          icases Hpost with ⟨%hm', %vsL, %vsR, %hrv, Hpool_u', HownL, HownR, #HinbL, #HinbR, Hwand, _, Hψ⟩
          iapply threadWP_fupd
          let pLR := sliceSplitPlaces b.place (sliceElemSz H_T hsized) mid64.toNat a_hi_list.length
          imod (loanAddrTok_alloc pLR.1) with ⟨%ℓL, #HaddrL⟩
          imod (loanAddrTok_alloc pLR.2) with ⟨%ℓR, #HaddrR⟩
          imodintro
          let bL : MutPlaceBind T GF Eff pc :=
            { innerTy := .slice (.typeVar 0), H_in := sliceHiTyRel H_T hsized, place := pLR.1, loan := ℓL }
          let bR : MutPlaceBind T GF Eff pc :=
            { innerTy := .slice (.typeVar 0), H_in := sliceHiTyRel H_T hsized, place := pLR.2, loan := ℓR }
          let retCur : CallBindCursor T GF Eff pc := { mutBinds := fun r => if r == .free 0 then [bL, bR] else [] }
          iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' HownL HownR Hwand Hpool'] Hpts
          · ipureintro; exact hjmp
          · isplitr [Hpool']
            · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
              iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
              isplitl [Hψ]; · iexact Hψ
              isplitl [Hpool_u']; · iexact Hpool_u'
              dsimp only [res_val]; rw [ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
              isplitl [HownL HownR]
              · have h_comp_sl :
                    List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) =
                      hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut) := by
                  rw [hvalid.ctx.carrier_ref, hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt]
                have h_ty_tup_eq :
                    (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) =
                      (hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut) ×
                       hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut)) := by
                  rw [h_comp_sl]
                have h_tup_c := mem_cast_prod_compat
                  (rfl : (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) =
                      (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))
                  h_ty_tup_eq h_comp_sl h_comp_sl
                  (pair_l1.1.take pair_l1.2.toNat, pair_l1.1.drop pair_l1.2.toNat)
                have h_map_take : ∀ {A B : Type} (h : A = B) (l : List A) (n : Nat),
                    cast (congrArg List h) (l.take n) = (cast (congrArg List h) l).take n := fun h l n => by subst h; rfl
                have h_map_drop : ∀ {A B : Type} (h : A = B) (l : List A) (n : Nat),
                    cast (congrArg List h) (l.drop n) = (cast (congrArg List h) l).drop n := fun h l n => by subst h; rfl
                have h_take_eq :
                    cast (hvalid.ctx.carrier_slice (.typeVar 0))
                      (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Mut)
                        (cast (hvalid.ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Mut,
                            .ref (.free 0) (.slice (.typeVar 0)) .Mut]) (cast (by rw [hsigOut]) a_out0)).1) =
                    (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1).take mid64.toNat := by
                  have h1 := h_tup_c.1
                  have he1 : HEq
                      (cast (hvalid.ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Mut,
                          .ref (.free 0) (.slice (.typeVar 0)) .Mut]) (cast (by rw [hsigOut]) a_out0)).1
                      (cast (by rw [hsigOut, hvalid.ctx.carrier_tuple]; rfl :
                        hvalid.ctx.carrier info.sig.output =
                          (hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut) ×
                           hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut))) a_out0).1 := by
                    congr 1; apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                  have h_a_out_eq :
                      cast (by rw [hsigOut, hvalid.ctx.carrier_tuple]; rfl :
                        hvalid.ctx.carrier info.sig.output =
                          (hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut) ×
                           hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut))) a_out0 =
                      cast h_ty_tup_eq (pair_l1.1.take pair_l1.2.toNat, pair_l1.1.drop pair_l1.2.toNat) := by
                    dsimp only [a_out0]; rw [cast_cast]
                  rw [h_a_out_eq] at he1
                  have h_eq1 :
                      cast (hvalid.ctx.carrier_slice (.typeVar 0))
                        (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Mut)
                          (cast (hvalid.ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Mut,
                              .ref (.free 0) (.slice (.typeVar 0)) .Mut]) (cast (by rw [hsigOut]) a_out0)).1) =
                      cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) (pair_l1.1.take pair_l1.2.toNat) :=
                    eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (he1.trans ((heq_of_eq h1.symm).trans ((cast_heq h_comp_sl _).trans (cast_heq _ _).symm)))))
                  rw [h_eq1, h_map_take (mem_carrier_typeVar hvalid.ctx hnt).symm pair_l1.1 pair_l1.2.toNat]
                  exact congrArg (List.take · _) (congrArg UScalar.toNat hmid_eq.symm)
                have h_drop_eq :
                    cast (hvalid.ctx.carrier_slice (.typeVar 0))
                      (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Mut)
                        (cast (hvalid.ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Mut,
                            .ref (.free 0) (.slice (.typeVar 0)) .Mut]) (cast (by rw [hsigOut]) a_out0)).2) =
                    (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1).drop mid64.toNat := by
                  have h2 := h_tup_c.2
                  have he2 : HEq
                      (cast (hvalid.ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Mut,
                          .ref (.free 0) (.slice (.typeVar 0)) .Mut]) (cast (by rw [hsigOut]) a_out0)).2
                      (cast (by rw [hsigOut, hvalid.ctx.carrier_tuple]; rfl :
                        hvalid.ctx.carrier info.sig.output =
                          (hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut) ×
                           hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut))) a_out0).2 := by
                    congr 1; apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                  have h_a_out_eq :
                      cast (by rw [hsigOut, hvalid.ctx.carrier_tuple]; rfl :
                        hvalid.ctx.carrier info.sig.output =
                          (hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut) ×
                           hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut))) a_out0 =
                      cast h_ty_tup_eq (pair_l1.1.take pair_l1.2.toNat, pair_l1.1.drop pair_l1.2.toNat) := by
                    dsimp only [a_out0]; rw [cast_cast]
                  rw [h_a_out_eq] at he2
                  have h_eq2 :
                      cast (hvalid.ctx.carrier_slice (.typeVar 0))
                        (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Mut)
                          (cast (hvalid.ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Mut,
                              .ref (.free 0) (.slice (.typeVar 0)) .Mut]) (cast (by rw [hsigOut]) a_out0)).2) =
                      cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) (pair_l1.1.drop pair_l1.2.toNat) :=
                    eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (he2.trans ((heq_of_eq h2.symm).trans ((cast_heq h_comp_sl _).trans (cast_heq _ _).symm)))))
                  rw [h_eq2, h_map_drop (mem_carrier_typeVar hvalid.ctx hnt).symm pair_l1.1 pair_l1.2.toNat]
                  exact congrArg (List.drop · _) (congrArg UScalar.toNat hmid_eq.symm)
                have hrelL : hvalid.bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized) hres_sl
                    (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Mut)
                      (cast (hvalid.ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Mut,
                          .ref (.free 0) (.slice (.typeVar 0)) .Mut]) (cast (by rw [hsigOut]) a_out0)).1)
                    (a_hi_list.take mid64.toNat) := by
                  rw [hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl, h_take_eq]
                  exact forall2_rel_take hrel_f2 mid64.toNat
                have hrelR : hvalid.bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized) hres_sl
                    (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Mut)
                      (cast (hvalid.ctx.carrier_tuple [.ref (.free 0) (.slice (.typeVar 0)) .Mut,
                          .ref (.free 0) (.slice (.typeVar 0)) .Mut]) (cast (by rw [hsigOut]) a_out0)).2)
                    (a_hi_list.drop mid64.toNat) := by
                  rw [hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl, h_drop_eq]
                  exact forall2_rel_drop hrel_f2 mid64.toNat
                iapply (slice_ownCallRet_tuple2_mut_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt info a_out0 rv bL bR H_T hsized hres_sl hsigOut ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hrv
                  hal_b hal_b (.slice vsL) (.slice vsR) (a_hi_list.take mid64.toNat) (a_hi_list.drop mid64.toNat) hrelL hrelR)
                isplitr; · iexact HaddrL
                isplitl [HownL]; · iexact HownL
                isplitr
                · iapply (placeInboundsFor_sliceSplitPlaces_fst H_T hsized haddr_b hsp_b.2.2.1 hm); iexact HinbL
                isplitr; · iexact HaddrR
                isplitl [HownR]; · iexact HownR
                iapply (placeInboundsFor_sliceSplitPlaces_snd H_T hsized haddr_b hsp_b.2.2.1 hm); iexact HinbR
              isplitl [Hwand]
              · unfold BackTupleSpec
                rw [backTupleSpecAux_single _ _ _ _ _ _ _ _ _ _ _ hdag_eq hno_ni]
                unfold MainBackClosureSpec
                iintro %_TermPost' %a_in' %Ψ_back Hpool_b Hwire Hwp_back
                have hmi : mainInSlotTysAt info (.free 0) = [.slice (.typeVar 0), .slice (.typeVar 0)] := by
                  rw [hinfo_eq, hsig]; exact sliceSplitAtMut_mainInSlotTys
                have hmo : mainOutSlotTysAt info (.free 0) = [.slice (.typeVar 0)] := by
                  rw [hinfo_eq, hsig]; exact sliceSplitAtMut_mainOutSlotTys
                have h_ret_mut : retCur.mutBinds (.free 0) = [bL, bR] := by simp [retCur]
                have h_in_dir2 : (info.sig.output.directMutSlotTysAt (.free 0)).length = 2 := by
                  rw [hsigOut]; rw [SymTy.directMutSlotTysAt.eq_def]
                  simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil]
                  rw [SymTy.directMutSlotTysAt.eq_def]; simp
                have h_in_proj0 : (info.sig.output.projMutSlotTysAt (.free 0)).length = 0 := by
                  rw [hsigOut]; rw [SymTy.projMutSlotTysAt.eq_def]
                  simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil]
                  rw [SymTy.projMutSlotTysAt.eq_def]; simp
                have h_in_nest0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.output.nestedMutInnerSlotsAt (.free 0) else []).length = 0 := by
                  rw [hno_ni]; rfl
                let a_in_pair : hvalid.ctx.carrier (.slice (.typeVar 0)) × hvalid.ctx.carrier (.slice (.typeVar 0)) :=
                  cast (by rw [hmi]; rfl) a_in'
                have h_unpack_in :
                    unpackRightProd hvalid.ctx (mainInSlotTysAt info (.free 0)) a_in' =
                    [⟨.slice (.typeVar 0), a_in_pair.1⟩, ⟨.slice (.typeVar 0), a_in_pair.2⟩] := by
                  rw [mem_unpackRightProd_pair hvalid.ctx hmi a_in']
                irevert Hwire; rw [h_ret_mut, h_unpack_in]; iintro Hwire
                icases (ownMainSlotTuple_direct_pair_mp hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt (.free 0) _ _ _ h_in_dir2 h_in_proj0 h_in_nest0 bL bR (.slice (.typeVar 0)) (.slice (.typeVar 0))
                  a_in_pair.1 a_in_pair.2) $$ Hwire with ⟨Hmut_L, Hmut_R⟩
                icases (ownMutBindPlace_elim_slice_typeVar0 hvalid.env hvalid.ctx hvalid.bridge γt bL
                  hsized hres_T rfl a_in_pair.1) $$ Hmut_L with ⟨%vsL', %aL'_hi, %⟨_, hrelL'⟩, _, HownL'⟩
                icases (ownMutBindPlace_elim_slice_typeVar0 hvalid.env hvalid.ctx hvalid.bridge γt bR
                  hsized hres_T rfl a_in_pair.2) $$ Hmut_R with ⟨%vsR', %aR'_hi, %⟨_, hrelR'⟩, _, HownR'⟩
                icases slice_ownHiPlace_pure_meta H_T hsized γt pLR.1 aL'_hi vsL' $$ HownL' with
                  ⟨%⟨hvlenL, hspL'⟩, HownL'⟩
                icases slice_ownHiPlace_pure_meta H_T hsized γt pLR.2 aR'_hi vsR' $$ HownR' with
                  ⟨%⟨hvlenR, hspR'⟩, HownR'⟩
                have haL_len : aL'_hi.length = mid64.toNat := by
                  have hm1 : pLR.1.ptr.metadata = some (.ElementCount (Int.ofNat aL'_hi.length)) := hspL'.1
                  have hm2 : pLR.1.ptr.metadata = some (.ElementCount (Int.ofNat mid64.toNat)) := rfl
                  rw [hm2] at hm1; injection hm1 with h1; injection h1 with h2
                  exact Int.ofNat.inj h2.symm
                have haR_len : aR'_hi.length = a_hi_list.length - mid64.toNat := by
                  have hm1 : pLR.2.ptr.metadata = some (.ElementCount (Int.ofNat aR'_hi.length)) := hspR'.1
                  have hm2 : pLR.2.ptr.metadata = some (.ElementCount (Int.ofNat (a_hi_list.length - mid64.toNat))) := rfl
                  rw [hm2] at hm1; injection hm1 with h1; injection h1 with h2
                  exact Int.ofNat.inj h2.symm
                icases Hwand $$ %aL'_hi %aR'_hi %vsL' %vsR' %⟨haL_len, haR_len⟩ HownL' HownR' with ⟨%vs', Hsl_upd⟩
                let aL'_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) :=
                  cast (by rw [hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt]) a_in_pair.1
                let aR'_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) :=
                  cast (by rw [hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt]) a_in_pair.2
                let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) :=
                  cast (by rw [hmo]; simp [rightProdType, hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt])
                    (aL'_l1 ++ aR'_l1)
                have h_f2_ty :
                    BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                      hvalid.ctx.dicts info hvalid.ctx.adtMap =
                    (rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier) →
                      _root_.ITree.ITree (termE ⊕ₑ Eff)
                        (rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))) := by
                  dsimp only [BackClosureTuple]
                  rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                  simp only [hno_ni, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
                have hIn_eq :
                    (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) =
                    rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier) := by
                  rw [hmi]; simp [rightProdType, hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt]
                have hcl_eq := slice_cast_closure1_app (Eff := Eff)
                  (A_in := rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                  (A_out := rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                  (B_in := List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
                  (B_out := List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
                  (F_back := BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                    hvalid.ctx.dicts info hvalid.ctx.adtMap)
                  h_bk_eq h_f2_ty hIn_eq
                  (by rw [hmo]; simp [rightProdType, hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt])
                  bk_fn a_in'
                have h_sl_eq : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) = hvalid.ctx.carrier (.slice (.typeVar 0)) := by
                  rw [hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt]
                have h_arg_compat := mem_cast_prod_compat hIn_eq.symm
                  (show rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier) =
                      (hvalid.ctx.carrier (.slice (.typeVar 0)) × hvalid.ctx.carrier (.slice (.typeVar 0))) by
                    rw [hmi]; rfl)
                  h_sl_eq h_sl_eq a_in'
                have h_arg_cast : cast hIn_eq.symm a_in' = (aL'_l1, aR'_l1) := by
                  ext1
                  · apply eq_of_heq
                    exact (cast_heq h_sl_eq _).symm.trans ((heq_of_eq h_arg_compat.1).trans (cast_heq _ _).symm)
                  · apply eq_of_heq
                    exact (cast_heq h_sl_eq _).symm.trans ((heq_of_eq h_arg_compat.2).trans (cast_heq _ _).symm)
                have hrelL'_f2 := (hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl _ _).mp hrelL'
                have hrelR'_f2 := (hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl _ _).mp hrelR'
                have h_len_L : aL'_l1.length = pair_l1.2.toNat := by
                  have h1 : aL'_l1.length = (cast (hvalid.ctx.carrier_slice (.typeVar 0)) a_in_pair.1).length := by
                    have hsub : ∀ {A B : Type} (hAB : A = B) (x : List A) (y : List B),
                        HEq x y → x.length = y.length := fun hAB x y he => by subst hAB; cases he; rfl
                    refine hsub (mem_carrier_typeVar hvalid.ctx hnt).symm _ _ ((cast_heq _ _).trans (cast_heq _ _).symm)
                  rw [h1, hrelL'_f2.length_eq, haL_len]; dsimp only [mid64]; rw [hmid_eq]
                have h_len_R : aR'_l1.length = pair_l1.1.length - pair_l1.2.toNat := by
                  have h1 : aR'_l1.length = (cast (hvalid.ctx.carrier_slice (.typeVar 0)) a_in_pair.2).length := by
                    have hsub : ∀ {A B : Type} (hAB : A = B) (x : List A) (y : List B),
                        HEq x y → x.length = y.length := fun hAB x y he => by subst hAB; cases he; rfl
                    refine hsub (mem_carrier_typeVar hvalid.ctx hnt).symm _ _ ((cast_heq _ _).trans (cast_heq _ _).symm)
                  rw [h1, hrelR'_f2.length_eq, haR_len, hlen_l1]; dsimp only [mid64]; rw [hmid_eq]
                have hcl_eq' : (cast h_f2_ty bk_raw) a_in' = pure a_out := by
                  dsimp only [bk_raw]; rw [hcl_eq, h_arg_cast]; dsimp only [bk_fn]
                  simp only [h_len_L, h_len_R, _root_.and_self, ↓reduceIte]
                  refine slice_cast_itree_pure _ (by rw [hmo]; simp [rightProdType, hvalid.ctx.carrier_slice,
                    mem_carrier_typeVar hvalid.ctx hnt]) _ a_out ?_
                  dsimp only [a_out]; exact (cast_heq _ _).symm
                irevert Hwp_back; rw [hcl_eq', wpWith_pure]; iintro Hwp_back
                imod Hwp_back with Hψ_back
                imodintro
                iexists a_out
                isplitl [Hpool_b]; · iexact Hpool_b
                isplitr [Hψ_back]
                · rw [hmut_eq, hproj_eq, hnest_eq, hnest_proj_eq]
                  let a_out_sl : hvalid.ctx.carrier (.slice (.typeVar 0)) :=
                    cast (by rw [hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt]) (aL'_l1 ++ aR'_l1)
                  have h_aout_eq : a_out = cast (by rw [hmo]; simp [rightProdType]) a_out_sl := by
                    apply eq_of_heq; dsimp only [a_out, a_out_sl]
                    exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
                  rw [h_aout_eq, mem_unpackRightProd_singleton_cast hvalid.ctx hmo a_out_sl]
                  have hd1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1 := by
                    rw [hsigIn]; simp [SymTy.directMutSlotTysAt.eq_def]
                  have hp0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0 := by
                    rw [hsigIn, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                    rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp
                  have hn0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                      info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt (.free 0)) else []).length = 0 := by
                    rw [hno_ni]; rfl
                  have hno_orig : (if info.sig.nestedInnerRegions.contains (.free 0) then
                      info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt (.free 0)) else []) = [] := by
                    rw [hno_ni]; rfl
                  iapply (ownMainSlotTuple_direct_singleton_mpr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                    γt (.free 0) _ _ _ _ _ hd1 hp0 hn0 (mem_projMutOrigAdtTysAt_flatMap_nil hp0) hno_orig
                    b (.slice (.typeVar 0)) a_out_sl
                    (({} : DagWirePreds T GF Eff pc hvalid.ctx).mainOutWire (.free 0))
                    (fun r => binds.shrBinds r ++ retCur.shrBinds r)
                    ({} : DagWirePreds T GF Eff pc hvalid.ctx).nestedInTicket)
                  have hrel_upd : hvalid.bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized) hres_sl
                      a_out_sl (aL'_hi ++ aR'_hi) := by
                    rw [hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl]
                    have h_app_eq :
                        cast (hvalid.ctx.carrier_slice (.typeVar 0)) a_out_sl =
                        cast (hvalid.ctx.carrier_slice (.typeVar 0)) a_in_pair.1 ++
                        cast (hvalid.ctx.carrier_slice (.typeVar 0)) a_in_pair.2 := by
                      have h_cast_list :
                          cast (hvalid.ctx.carrier_slice (.typeVar 0)) a_out_sl =
                          cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) (aL'_l1 ++ aR'_l1) := by
                        apply eq_of_heq; dsimp only [a_out_sl]
                        exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                      have h_map_app : ∀ {A B : Type} (h : A = B) (l₁ l₂ : List A),
                          cast (congrArg List h) (l₁ ++ l₂) = cast (congrArg List h) l₁ ++ cast (congrArg List h) l₂ := by
                        intro A B h l₁ l₂; subst h; rfl
                      rw [h_cast_list, h_map_app (mem_carrier_typeVar hvalid.ctx hnt).symm]
                      have h1 : cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) aL'_l1 =
                          cast (hvalid.ctx.carrier_slice (.typeVar 0)) a_in_pair.1 := by
                        apply eq_of_heq; dsimp only [aL'_l1]
                        exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                      have h2 : cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) aR'_l1 =
                          cast (hvalid.ctx.carrier_slice (.typeVar 0)) a_in_pair.2 := by
                        apply eq_of_heq; dsimp only [aR'_l1]
                        exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                      rw [h1, h2]
                    rw [h_app_eq]
                    exact forall2_rel_append hrelL'_f2 hrelR'_f2
                  iapply (ownMutBindPlace_restore_slice_typeVar0 hvalid.bridge γt b hsized hres_T
                    hb_nb her_b a_out_sl (aL'_hi ++ aR'_hi) (.slice vs') hal_b hrel_upd)
                  isplitr; · iexact Haddr_b
                  isplitl [Hsl_upd]; · iexact Hsl_upd
                  iexact Hinb_b
                · iexact Hψ_back
              · iapply (ShrReturnWands_of_noCompound binds retCur γt (by
                  intro ρ hρ; rw [hact, List.mem_singleton] at hρ; subst hρ; exact hcomp_eq))
                rw [hact]
                iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                iintro _; rw [hshr_eq]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
            · iexact Hpool'
      · have hm_l1 : ¬ (pair_l1.2.toNat ≤ pair_l1.1.length) := by rw [← hmid_eq, hlen_l1]; exact hm
        have hit_ab :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (sliceSplitAtMutPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig hinfo_eq
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) = TermE.term .Abort := by
          unfold sliceSplitAtMutPolyITreeModel slice_split_at_mut_itree
          have h_eq_pl :
              (cast _ (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
                List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64) = pair_l1 := rfl
          dsimp only; rw [h_eq_pl]; simp only [hm_l1, ↓reduceIte]
          change cast _ (cast _ (TermE.term .Abort >>= _)) = TermE.term .Abort
          rw [TermE.term_bind, cast_cast]
          have h_ty_it :
              ((List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) ×
                ((List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) →
                  _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) =
              (if info.sig.hasNonStaticMutSignature then
                hvalid.ctx.carrier info.sig.output ×
                BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
              else hvalid.ctx.carrier info.sig.output) := by
            rw [hmut_true]; simp only [↓reduceIte]; rw [h_bk_eq, h_out_eq]
          exact slice_cast_itree_abort _ h_ty_it
        irevert Hwp; dsimp only; rw [hit_ab, wpWith_term_eq]; iintro Hterm
        imod Hterm with Hterm; imodintro
        have Hwp_ab_lem : TermPost .Abort ⊢@{IProp GF}
            wpWith (MSpecs γt) ⊤ TermPost (slice_split_at_mut_itree (Eff := Eff) a_hi_list mid64)
              (fun _ => iprop(⌜False⌝)) := by
          rw [slice_split_at_mut_itree_eq_abort a_hi_list mid64 (Nat.lt_of_not_le hm), wpWith_term_eq]
          iintro Ht; imodintro; iexact Ht
        ihave Hwp_ab := Hwp_ab_lem $$ Hterm
        ihave Hsa_wp := Hcore $$ %b.place %a_hi_list %vs_b %mid64 %(fun _ => iprop(⌜False⌝))
        iapply Hsa_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([ap0, ap1])
          %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)),
             (.Int mid64.val, .Int (IntType.usizeTy T))])
          %callee_ret_ty [] [Hown_b' Hpool_u Hwp_ab Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · unfold sliceSplitAtMutLFnSpec
            isplitr; · ipureintro; exact ⟨rfl, haddr_b, hvlen ▸ hsp_b.1, hsp_b.2.1⟩
            isplitl [Hpool_u]; · iexact Hpool_u
            isplitl [Hown_b']; · iexact Hown_b'
            isplitr; · iexact Hinb_sz
            iexact Hwp_ab
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, _⟩ _
          irevert Hpost; dsimp only [sliceSplitAtMutLFnSpec]
          iintro ⟨%_, %_, %_, %_, _, _, _, _, _, _, %hf⟩
          exact False.elim hf

/-- Canonical `ExternFunCharon` builder for `<[T]>::split_at_mut`. -/
noncomputable def mkSliceSplitAtMutExternFunCharon
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat) (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = sliceSplitAtMutSig) (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (fnName : FnName) (mfn : MiniRust.Function)
          (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (p_slice : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal) (mid : Usize64)
          (Ψ : ((List H_T.HiTy × List H_T.HiTy) ×
            (List H_T.HiTy → List H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T⌝ -∗
          lfn_wp pc TermPost mfn (sliceSplitAtMutLFnSpec MSpecs TermPost H_T hsized p_slice xs vs mid Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (_hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        ∃ (H_T : HiTyRel T GF Eff pc) (_hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (a0 a1 : LocalName),
          hvalid.env.resolve? (.typeVar 0) = some H_T ∧
          mfn.args = [a0, a1]) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel := sliceSplitAtMutPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig hinfo_eq
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_T, hsized, a0, a1, hres_T, hargs_fn⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (sliceSplitAtMut_aeneasPolyFnSpec_of_core hptr8 MSpecs TermPost hvalid info hinf hsig hinfo_eq
      hnt hadt hres_T hsized (placeInboundsFor_slice_to_slicePlaceInboundsFor H_T hsized)
      binds mfn ⟨a0, a1, hargs_fn⟩ fnEnv.opaqueSpec)
    iintro %p_slice %xs %vs %mid %Ψ
    ihave Hc := hCore $$ [Hsglob Hspecs]
    · isplitr; · iexact Hsglob
      iexact Hspecs
    iapply Hc $$ %hvalid %hinst %fnName %mfn %H_T %hsized %p_slice %xs %vs %mid %Ψ []
    ipureintro; exact ⟨hkey, hfn, hres_T⟩

end SliceSplitAtSection

/-! ### 4.3 `core::slice::from_raw_parts{,_mut}` Raw-Pointer `CrateFnSpecsCharon` Adapters -/

section FromRawPartsCrateAdapters

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Package `SliceOpsWPCore.ptrSliceFromRawParts_lfn_wp` into `LAllFnSpecs` over `singletonFnSpec`. -/
theorem ptrSliceFromRawParts_LAllFnSpecs
    (hwide : Target.WidePtrWf T) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (fnName : FnName) (func : Function) (hfn : pc.env.prog.functions.get fnName = some func)
    (ret a0 a1 t3 t4 : LocalName) (b0 : BbName) (in_ptr_ty : PtrType)
    (q : Qp) (ptr : MrPtr) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit))
    (len : Usize64) (Ψ : List H_T.HiTy → IProp GF)
    (hin_mk : in_ptr_ty.metaKind = .None) (hin_safe : in_ptr_ty.safePointee = none)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_3r : t3 ≠ ret) (hdist_3a0 : t3 ≠ a0) (hdist_3a1 : t3 ≠ a1)
    (hdist_4r : t4 ≠ ret) (hdist_4a0 : t4 ≠ a0) (hdist_4a1 : t4 ≠ a1) (hdist_43 : t4 ≠ t3)
    (hfret : func.locals.get ret = some (.Ptr (.Raw .ElementCount)))
    (hfa0 : func.locals.get a0 = some (.Ptr in_ptr_ty))
    (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T)))
    (hft3 : func.locals.get t3 = some (.Ptr in_ptr_ty))
    (hft4 : func.locals.get t4 = some (.Int (IntType.usizeTy T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true,
       .StorageLive t3, .Assign (.Local t3) (.Load (.Local a0)), .StorageLive t4, .Assign (.Local t4) (.Load (.Local a1)),
       .Assign (.Local ret) (.BinOp (.ConstructWidePointer (.Raw .ElementCount)) (.Load (.Local t3)) (.Load (.Local t4))),
       .StorageDead t4, .StorageDead t3], .Return, .Regular⟩) :
    ⊢@{IProp GF}
      LAllFnSpecs pc TermPost
        (singletonFnSpec fnName (sliceFromRawPartsLFnSpec MSpecs TermPost H_T hsized in_ptr_ty q ptr xs ws len Ψ)) := by
  iapply (lfn_spec_to_LAllFnSpecs_singleton pc TermPost fnName func _ hfn)
  unfold lfn_spec; imodintro
  iapply (ptrSliceFromRawParts_lfn_wp hwide TermPost MSpecs H_T hsized func ret a0 a1 t3 t4 b0 in_ptr_ty
    q ptr xs ws len Ψ hin_mk hin_safe hwf hargs hret hstart hdist_3r hdist_3a0 hdist_3a1
    hdist_4r hdist_4a0 hdist_4a1 hdist_43 hfret hfa0 hfa1 hft3 hft4 hbb0)

/-- Package `SliceOpsWPCore.ptrSliceFromRawPartsMut_lfn_wp` into `LAllFnSpecs` over `singletonFnSpec`. -/
theorem ptrSliceFromRawPartsMut_LAllFnSpecs
    (hwide : Target.WidePtrWf T) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (fnName : FnName) (func : Function) (hfn : pc.env.prog.functions.get fnName = some func)
    (ret a0 a1 t3 t4 : LocalName) (b0 : BbName) (in_ptr_ty : PtrType)
    (ptr : MrPtr) (xs : List H_T.HiTy) (len : Usize64) (Ψ : List H_T.HiTy → IProp GF)
    (hin_mk : in_ptr_ty.metaKind = .None) (hin_safe : in_ptr_ty.safePointee = none)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_3r : t3 ≠ ret) (hdist_3a0 : t3 ≠ a0) (hdist_3a1 : t3 ≠ a1)
    (hdist_4r : t4 ≠ ret) (hdist_4a0 : t4 ≠ a0) (hdist_4a1 : t4 ≠ a1) (hdist_43 : t4 ≠ t3)
    (hfret : func.locals.get ret = some (.Ptr (.Raw .ElementCount)))
    (hfa0 : func.locals.get a0 = some (.Ptr in_ptr_ty))
    (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T)))
    (hft3 : func.locals.get t3 = some (.Ptr in_ptr_ty))
    (hft4 : func.locals.get t4 = some (.Int (IntType.usizeTy T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true,
       .StorageLive t3, .Assign (.Local t3) (.Load (.Local a0)), .StorageLive t4, .Assign (.Local t4) (.Load (.Local a1)),
       .Assign (.Local ret) (.BinOp (.ConstructWidePointer (.Raw .ElementCount)) (.Load (.Local t3)) (.Load (.Local t4))),
       .StorageDead t4, .StorageDead t3], .Return, .Regular⟩) :
    ⊢@{IProp GF}
      LAllFnSpecs pc TermPost
        (singletonFnSpec fnName (sliceFromRawPartsMutLFnSpec MSpecs TermPost H_T hsized in_ptr_ty ptr xs len Ψ)) := by
  iapply (lfn_spec_to_LAllFnSpecs_singleton pc TermPost fnName func _ hfn)
  unfold lfn_spec; imodintro
  iapply (ptrSliceFromRawPartsMut_lfn_wp hwide TermPost MSpecs H_T hsized func ret a0 a1 t3 t4 b0 in_ptr_ty
    ptr xs len Ψ hin_mk hin_safe hwf hargs hret hstart hdist_3r hdist_3a0 hdist_3a1
    hdist_4r hdist_4a0 hdist_4a1 hdist_43 hfret hfa0 hfa1 hft3 hft4 hbb0)

/-- Lookup helper exposing any registered raw-pointer `sliceFromRawParts{,Mut}LFnSpec` from
    `CrateFnSpecsCharon` (`fnEnv.rawUnsafeSpecs`). -/
theorem sliceFromRawParts_crateFnSpecs_lookup {krate : Crate} (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate) (fnName : FnName) (spec : LFnSpec GF)
    (hp : (fnName, spec) ∈ fnEnv.rawUnsafeSpecs) {mfn : Function}
    (hfn : pc.env.prog.functions.get fnName = some mfn) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      LAllFnSpecs pc TermPost (singletonFnSpec fnName spec) :=
  (CrateFnSpecsCharon.lookup_raw pc tbl TermPost MSpecs krate fnEnv hp hfn).trans
    (lfn_spec_to_LAllFnSpecs_singleton pc TermPost fnName mfn spec hfn)

end FromRawPartsCrateAdapters

/-! ### 4.4 Silent Kernel Sanity Canaries (`0` Banned Tokens) -/

section SliceOpsWPCanaries

private theorem canary_sliceLenSig_noMut : sliceLenSig.hasNonStaticMutSignature = false :=
  sliceLenSig_hasNonStaticMut

private theorem canary_sliceIndexShrSig_noMut : sliceIndexShrSig.hasNonStaticMutSignature = false :=
  sliceIndexShrSig_hasNonStaticMut

private theorem canary_sliceIndexMutSig_mut : sliceIndexMutSig.hasNonStaticMutSignature = true :=
  sliceIndexMutSig_hasNonStaticMut

private theorem canary_arrayIndexShrSig_noMut (N : Nat) :
    (arrayIndexShrSig N).hasNonStaticMutSignature = false :=
  arrayIndexShrSig_hasNonStaticMut N

private theorem canary_arrayIndexMutSig_mut (N : Nat) :
    (arrayIndexMutSig N).hasNonStaticMutSignature = true :=
  arrayIndexMutSig_hasNonStaticMut N

private theorem canary_sliceSplitAtSig_noMut : sliceSplitAtSig.hasNonStaticMutSignature = false :=
  sliceSplitAtSig_hasNonStaticMut

private theorem canary_sliceSplitAtMutSig_mut : sliceSplitAtMutSig.hasNonStaticMutSignature = true :=
  sliceSplitAtMutSig_hasNonStaticMut

private theorem canary_slice_split_at_mut_inBounds {Eff : _root_.ITree.Effect.{0}}
    (xs : List Nat) (mid : Usize64) (h : mid.toNat ≤ xs.length) :
    (slice_split_at_mut_itree xs mid :
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        ((List Nat × List Nat) × (List Nat → List Nat → _root_.ITree.ITree (termE ⊕ₑ Eff) (List Nat)))) =
      _root_.Pure.pure ((xs.take mid.toNat, xs.drop mid.toNat), fun l' r' =>
        if l'.length = mid.toNat ∧ r'.length = xs.length - mid.toNat then
          _root_.Pure.pure (l' ++ r')
        else
          TermE.term .Abort) :=
  slice_split_at_mut_itree_eq_pure xs mid h

end SliceOpsWPCanaries

end Aeneas.Stdlib
