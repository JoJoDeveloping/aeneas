/-
  High-Level `aeneasPolyFnSpec` & `ExternFunCharon` Bridges for Slice & Array Operations
  (`Aeneas.Stdlib.SliceOpsWP`, Wave-4A `M68c`):
  - **Section 3**: `SlicePlaceInboundsFor`, `<[T]>::len`, `<[T]>::index`, and `<[T]>::index_mut`
    (`aeneasPolyFnSpec` + `ExternFunCharon`), cleanly parameterized on `hSliceInb` (`[B3a]` link).
  - **Section 4**: Fixed-size arrays `<[T; N]>` (`Index`/`IndexMut`), `<[T]>::split_at` /
    `<[T]>::split_at_mut`, `core::slice::from_raw_parts{,_mut}` raw adapters, and kernel canaries.
-/
import Proofs.Aeneas.Stdlib.MemAndSliceOpsWP
import Proofs.Aeneas.Stdlib.SliceOpsWPCore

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

/-! ## Section 3: `SlicePlaceInboundsFor`, `<[T]>::len`, `<[T]>::index`, & `<[T]>::index_mut` -/

section SliceHighLevelHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Target `.Slice` metadata inbounds predicate linking `PlaceInboundsFor (sliceHiTyRel H_T hsized)`
    to `live_place_inbounds T p ⟨cnt.toNat * elemSz.raw⟩ ∗ ⌜SliceAddrBounds T p elemSz cnt.toNat⌝` (`[B3a]`). -/
noncomputable def SlicePlaceInboundsFor (elemSz : Size) (p : MrPlace) : IProp GF :=
  match p.ptr.metadata with
  | some (.ElementCount cnt) =>
    if 0 ≤ cnt then
      iprop(live_place_inbounds T p ⟨cnt.toNat * elemSz.raw⟩ ∗
        ⌜SliceAddrBounds T p elemSz cnt.toNat⌝)
    else iprop(emp)
  | _ => iprop(emp)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem slicePlaceInboundsFor_elim (elemSz : Size) (p : MrPlace) (len : Nat)
    (hmeta : p.ptr.metadata = some (.ElementCount (Int.ofNat len))) :
    SlicePlaceInboundsFor (T := T) (GF := GF) elemSz p ⊢@{IProp GF}
      live_place_inbounds T p ⟨len * elemSz.raw⟩ ∗ ⌜SliceAddrBounds T p elemSz len⌝ := by
  unfold SlicePlaceInboundsFor
  rw [hmeta]
  have hnn : 0 ≤ Int.ofNat len := Int.natCast_nonneg len
  have htn : (Int.ofNat len).toNat = len := Int.toNat_natCast len
  simp only [hnn, ↓reduceIte, htn]
  exact .rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem placeInboundsFor_slice_to_slicePlaceInboundsFor (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) (p : MrPlace) :
    PlaceInboundsFor (sliceHiTyRel H_T hsized) p ⊢@{IProp GF}
      SlicePlaceInboundsFor (sliceElemSz H_T hsized) p := by
  rw [placeInboundsFor_sliceHiTyRel H_T hsized p]
  unfold SlicePlaceInbounds SlicePlaceInboundsFor
  cases p.ptr.metadata with
  | none => dsimp only; iintro ⟨_, %hf⟩; exact False.elim hf
  | some md =>
    cases md with
    | ElementCount cnt =>
      dsimp only; iintro ⟨_, %⟨hnn, hb⟩, #Hinb⟩
      simp only [hnn, ↓reduceIte]
      isplitr; · iexact Hinb
      ipureintro; exact hb
    | VTablePointer _ => dsimp only; iintro ⟨_, %hf⟩; exact False.elim hf

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem sizedPlaceAddrBounds_sliceElemPlace (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    {p : MrPlace} {len i : Nat}
    (haddr : SliceAddrBounds T p (sliceElemSz H_T hsized) len)
    (hal : (sliceElemAl H_T hsized).isAligned p.ptr.thin_pointer.addr = true)
    (hi : i < len) :
    SizedPlaceAddrBounds T (sliceElemPlace p (sliceElemSz H_T hsized) i)
      (sliceElemSz H_T hsized) (sliceElemAl H_T hsized) := by
  let elemSz := sliceElemSz H_T hsized
  let elemAl := sliceElemAl H_T hsized
  have hdvd : elemSz.bytes % elemAl.bytes = 0 :=
    Ty.wf_layout_sized_aligned T pc.env.prog H_T.semInterp.resolvedTy.ty elemSz elemAl
      H_T.semInterp.tyWf.ty_wf (sliceElem_layout H_T hsized)
  refine ⟨(haddr.elem_at hi).1, ?_, ?_⟩
  · rw [sliceElemPlace_addr]; exact array_elem_aligned_step hal hdvd i
  · have hsucc := (haddr.mono_le (Nat.succ_le_of_lt hi)).2.2.2
    have hend :
        (sliceElemPlace p elemSz i).ptr.thin_pointer.addr + elemSz.bytes =
          p.ptr.thin_pointer.addr + elemSz.bytes * Int.ofNat (i + 1) := by
      rw [sliceElemPlace_addr]
      simp only [Size.bytes, Int.ofNat_eq_natCast, ← Int.natCast_mul, ← Int.natCast_add,
        Int.add_assoc]
      congr 2; rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    rw [hend]; exact hsucc

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_shrHiPlace_pure_meta (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (q : Qp) (p_slice : MrPlace)
    (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal) :
    (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us) ⊢@{IProp GF}
      ⌜ws.length = xs.length ∧ us.length = xs.length ∧
        SlicePlacePure T p_slice (sliceElemAl H_T hsized) xs.length⌝ ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us) := by
  let br := sliceDirectBridge H_T hsized
  unfold HiTyRel.shrHiPlace
  dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceShrRel]
  iintro ⟨⟨%hwlen, HshrRel⟩, Hspl⟩
  ihave %hzlen := BigSepL2.bigSepL2_length $$ HshrRel
  have hus_len : us.length = xs.length := by
    have hz : (xs.zip ws).length = min xs.length ws.length := List.length_zip
    omega
  icases (br.shrPlace_slice_iff γt q p_slice us).mp $$ Hspl with Hspl'
  iunfold sliceShrPlace at Hspl'
  icases Hspl' with ⟨%hp_pure, Helems⟩
  isplitr
  · ipureintro; exact ⟨hwlen, hus_len, hus_len ▸ hp_pure⟩
  · isplitl [HshrRel]
    · isplitr; · ipureintro; exact hwlen
      iexact HshrRel
    · iapply (br.shrPlace_slice_iff γt q p_slice us).mpr
      dsimp only [sliceShrPlace]
      isplitr; · ipureintro; exact hp_pure
      iexact Helems

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_ownHiPlace_pure_meta (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p_slice : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal) :
    (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs) ⊢@{IProp GF}
      ⌜vs.length = xs.length ∧ SlicePlacePure T p_slice (sliceElemAl H_T hsized) xs.length⌝ ∗
      (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs) := by
  iintro Hsl
  irevert Hsl; dsimp only [sliceHiTyRel]; iintro Hsl
  icases slice_ownHiPlace_meta_withSem H_T _ (sliceDirectBridge H_T hsized) γt p_slice xs vs $$ Hsl with
    ⟨%⟨hlen, hsp⟩, Hsl⟩
  isplitr; · ipureintro; exact ⟨hlen, hlen ▸ hsp⟩
  iexact Hsl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_shrHiPlace_congr_H_slice {H₁ : HiTyRel T GF Eff pc} (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (h : H₁ = sliceHiTyRel H_T hsized)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : H₁.HiTy) (w : H₁.ShrWit) (u : LLBCVal) :
    let a_sl : List H_T.HiTy := cast (congrArg HiTyRel.HiTy h) a
    let w_sl : List H_T.ShrWit := cast (congrArg HiTyRel.ShrWit h) w
    H₁.shrHiPlace γt q p a w u ⊢@{IProp GF}
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p a_sl w_sl u := by
  subst h; exact .rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_shrHiPlace_congr_H_slice_symm {H₁ : HiTyRel T GF Eff pc} (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (h : H₁ = sliceHiTyRel H_T hsized)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : H₁.HiTy) (w : H₁.ShrWit) (u : LLBCVal) :
    let a_sl : List H_T.HiTy := cast (congrArg HiTyRel.HiTy h) a
    let w_sl : List H_T.ShrWit := cast (congrArg HiTyRel.ShrWit h) w
    (sliceHiTyRel H_T hsized).shrHiPlace γt q p a_sl w_sl u ⊢@{IProp GF}
      H₁.shrHiPlace γt q p a w u := by
  subst h; exact .rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem sliceShrHiPlace_val_eq_slice (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (q : Qp) (p_slice : MrPlace)
    (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (u : LLBCVal) :
    (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws u ⊢@{IProp GF}
      ∃ us : List LLBCVal, ⌜u = .slice us⌝ ∗
        (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us) := by
  cases u with
  | slice us =>
    iintro H; iexists us; isplitr; · ipureintro; rfl
    iexact H
  | _ =>
    iunfold HiTyRel.shrHiPlace; dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceShrRel]
    iintro ⟨%hf, _⟩; exact False.elim hf

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem usize64_eq_of_val_eq {u v : Usize64} (h : u.val = v.val) : u = v := by
  rcases u with ⟨bu⟩; rcases v with ⟨bv⟩
  dsimp only [UScalar.val, UScalar.toNat] at h
  have hn : bu.toNat = bv.toNat := Int.ofNat.inj h
  exact congrArg UScalar.mk (BitVec.eq_of_toNat_eq hn)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem uscalar_cast_val {n m : Nat} (h : n = m) (u : UScalar n .Usize) :
    (cast (congrArg (fun k => UScalar k .Usize) h) u).val = u.val := by
  subst h; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem slice_evalHiCarrier_slice_adt {krate : Crate} {fd : FunDecl}
    (tyC : Fin fd.generics.numTypes → Type) (cV : Fin fd.generics.numConsts → Int)
    {lay : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyC cV lay) (adtMap : AdtCarrierMap)
    (elem : SymTy) :
    evalHiCarrier krate fd tyC cV dicts (.slice elem) adtMap =
      List (evalHiCarrier krate fd tyC cV dicts elem adtMap) := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem slice_evalHiCarrier_usize_adt {krate : Crate} {fd : FunDecl}
    (tyC : Fin fd.generics.numTypes → Type) (cV : Fin fd.generics.numConsts → Int)
    {lay : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyC cV lay) (adtMap : AdtCarrierMap) :
    evalHiCarrier krate fd tyC cV dicts (.scalar (.Integer (.Unsigned .Usize))) adtMap = Usize64 := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem forall2_rel_get {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), R (xs[i]'hx) (ys[i]'hy)
  | _x :: _, _y :: _, .cons hxy _, 0, _, _ => hxy
  | _ :: _, _ :: _, .cons _ htl, i + 1, hx, hy =>
    forall2_rel_get htl i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem list_forall2_cast_left {A B C : Type} {R : B → C → Prop}
    (hAB : List A = List B) (h_el : A = B) (l : List A) (xs : List C) :
    List.Forall₂ R (cast hAB l) xs →
      l.length = xs.length ∧
      ∀ i (hiA : i < l.length) (hiC : i < xs.length), R (cast h_el (l[i]'hiA)) (xs[i]'hiC) := by
  subst h_el; intro hf; exact ⟨hf.length_eq, fun i hiA hiC => forall2_rel_get hf i hiA hiC⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem forall2_rel_set {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ∀ (i : Nat) {a : α} {b : β}, R a b → List.Forall₂ R (xs.set i a) (ys.set i b)
  | [], [], .nil, _, _, _, _ => .nil
  | _ :: _xs, _ :: _ys, .cons _ htl, 0, _, _, hab => .cons hab htl
  | _ :: _xs, _ :: _ys, .cons hxy htl, i + 1, _a, _b, hab =>
    .cons hxy (forall2_rel_set htl i hab)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem forall2_rel_take {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ∀ (n : Nat), List.Forall₂ R (xs.take n) (ys.take n)
  | _, _, _, 0 => .nil
  | [], [], .nil, _ + 1 => .nil
  | _ :: _xs, _ :: _ys, .cons hxy htl, n + 1 => .cons hxy (forall2_rel_take htl n)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem forall2_rel_drop {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ∀ (n : Nat), List.Forall₂ R (xs.drop n) (ys.drop n)
  | _, _, h, 0 => h
  | [], [], .nil, _ + 1 => .nil
  | _ :: _xs, _ :: _ys, .cons _ htl, n + 1 => forall2_rel_drop htl n

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem forall2_rel_append {α β : Type} {R : α → β → Prop} :
    ∀ {xs₁ xs₂ : List α} {ys₁ ys₂ : List β},
      List.Forall₂ R xs₁ ys₁ → List.Forall₂ R xs₂ ys₂ →
      List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | [], _, [], _, .nil, h₂ => h₂
  | _ :: _xs₁, _xs₂, _ :: _ys₁, _ys₂, .cons hxy htl, h₂ => .cons hxy (forall2_rel_append htl h₂)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem resolveSymHiTyRel?_slice_typeVar0 (env : HiTypeEnv T GF Eff pc)
    {H_T : HiTyRel T GF Eff pc} (hres : env.resolve? (.typeVar 0) = some H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) :
    env.resolve? (.slice (.typeVar 0)) = some (sliceHiTyRel H_T hsized) := by
  dsimp only [HiTypeEnv.resolve?] at hres ⊢
  rw [resolveSymHiTyRel?_slice, hres]
  simp [hsized]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem symTy_eq_slice_typeVar_of_eraseSlotTy_eq_hasBorrows_false
    {t : SymTy} {vid : TypeVarId}
    (hnb : t.hasBorrows = false)
    (her : t.eraseSlotTy = .slice (.typeVar vid)) :
    t = .slice (.typeVar vid) := by
  cases t with
  | slice elem =>
    rw [SymTy.hasBorrows.eq_def] at hnb
    have hel_er : elem.eraseSlotTy = .typeVar vid := by simpa [SymTy.eraseSlotTy] using her
    rw [symTy_eq_typeVar_of_eraseSlotTy_eq_hasBorrows_false hnb hel_er]
  | ref _ _ _ => rw [SymTy.hasBorrows.eq_def] at hnb; cases hnb
  | _ => simp [SymTy.eraseSlotTy] at her

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem symTy_eq_slice_typeVar_of_eraseSlotTy_eq_resolve_some
    {env : HiTypeEnv T GF Eff pc} {t : SymTy} {vid : TypeVarId}
    (her : t.eraseSlotTy = .slice (.typeVar vid)) (hres : (env.resolve? t).isSome = true) :
    t = .slice (.typeVar vid) := by
  cases t with
  | slice elem =>
    dsimp only [HiTypeEnv.resolve?] at hres
    rw [resolveSymHiTyRel?_slice] at hres
    cases h_el : env.resolve? elem with
    | none => simp [HiTypeEnv.resolve?] at h_el; simp [h_el] at hres
    | some _ =>
      have hel_er : elem.eraseSlotTy = .typeVar vid := by simpa [SymTy.eraseSlotTy] using her
      have h_eq := symTy_eq_typeVar_of_eraseSlotTy_eq_resolve_some hel_er h_el
      subst h_eq; rfl
  | ref _ _ _ => simp [HiTypeEnv.resolve?, resolveSymHiTyRel?.eq_def] at hres
  | _ => simp [SymTy.eraseSlotTy] at her

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_ownCallValCore_ref_shr_none_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Shared)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc)
    (hnb : inner.hasBorrows = false)
    (hpop : popCallShrBind cur ρ = (none, cur₁)) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false (.ref ρ inner .Shared) a_l1 mv ty_mr cur ⊢@{IProp GF}
      iprop(⌜False⌝) := by
  have h_shr : (SymTy.ref ρ inner .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [ownCallValCore.eq_def]; simp [h_shr, hnb, hpop]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_ownCallValCore_ref_shr_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Shared)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc) (b : ShrPlaceBind T GF Eff pc)
    (hnb : inner.hasBorrows = false) (hpop : popCallShrBind cur ρ = (some b, cur₁))
    {H_in : HiTyRel T GF Eff pc} (hres : env.resolve? inner = some H_in) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false (.ref ρ inner .Shared) a_l1 mv ty_mr cur ⊢@{IProp GF}
      ∃ hH : b.H_in = H_in,
        ⌜mv = .Ptr b.place.ptr ∧
          ty_mr = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) ∧
          b.place.aligned = true ∧
          b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
          bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Shared) a_l1) (hH ▸ b.a_hi)⌝ ∗
        (b.loan ↦addr b.place) ∗
        b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗
        PlaceInboundsFor b.H_in b.place := by
  have h_shr : (SymTy.ref ρ inner .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [ownCallValCore.eq_def]
  simp only [h_shr, hpop, hnb, Bool.not_true, Bool.not_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'; rw [hres] at h'; cases h'
    iintro ⟨%hH, %⟨h1, h2, h3, h4, _, h5⟩, Hrest⟩
    iexists hH
    isplitr; · ipureintro; exact ⟨h1, h2, h3, h4, h5⟩
    iexact Hrest

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_ownCallRet_ref_inner_shr_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (info : InferredSigSlots)
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue)
    (ρ : RegionVar) (inner : SymTy) (b_ret : ShrPlaceBind T GF Eff pc)
    (H_in : HiTyRel T GF Eff pc) (hnb : inner.hasBorrows = false) (hres : env.resolve? inner = some H_in)
    (h_out : info.sig.output = .ref ρ inner .Shared)
    (h_b_in : b_ret.innerTy = inner) (h_b_H : b_ret.H_in = H_in)
    (hp : rv = .Ptr b_ret.place.ptr ∧ b_ret.place.aligned = true ∧
      bridge.rel inner H_in hres
        (cast (ctx.carrier_ref ρ inner .Shared) (cast (by rw [h_out]) a_ret))
        (h_b_H ▸ b_ret.a_hi)) :
    (b_ret.loan ↦addr b_ret.place) ∗
      b_ret.H_in.shrHiPlace γt b_ret.q b_ret.place b_ret.a_hi b_ret.w b_ret.u ∗
      PlaceInboundsFor b_ret.H_in b_ret.place ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec
        { shrBinds := fun r => if r == ρ then [b_ret] else [] } γt a_ret rv := by
  let retCur : CallBindCursor T GF Eff pc := { shrBinds := fun r => if r == ρ then [b_ret] else [] }
  change _ ⊢@{IProp GF} OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv
  unfold OwnCallRet
  iintro ⟨#Haddr, Hshr, #Hinb⟩
  iexists (.Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee))
  have hpop_ret : popCallShrBind retCur ρ = (some b_ret, { shrBinds := fun _ => [] }) := by
    unfold popCallShrBind retCur
    simp only [beq_self_eq_true, ↓reduceIte]
    congr 2; funext r; split <;> simp_all
  have h_pop_congr :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂),
        HEq a₁ a₂ →
        popCallValBindsVal ctx opaqueSpec γt false τ₁ a₁ retCur =
          popCallValBindsVal ctx opaqueSpec γt false τ₂ a₂ retCur := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  have h_pop_eq :
      popCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret retCur =
        (true, ({ shrBinds := fun _ => [] } : CallBindCursor T GF Eff pc)) := by
    rw [h_pop_congr _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
        popCallValBindsVal_ref_shr_borrowFree ctx opaqueSpec γt false ρ inner _ retCur hnb,
        hpop_ret]
    rfl
  have h_core_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂),
        HEq a₁ a₂ →
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ a₁ rv
            (.Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee)) retCur =
          ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ a₂ rv
            (.Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee)) retCur := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  rw [h_pop_eq, h_core_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm]
  have h_shr_eq : (ownCallValCore env ctx bridge opaqueSpec γt 32 false (.ref ρ inner .Shared)
      (cast (by rw [h_out]) a_ret) rv (.Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee)) retCur) =
      match popCallShrBind retCur ρ with
      | (none, _) => iprop(⌜False⌝)
      | (some b, _) =>
        match hres' : env.resolve? inner with
        | none => iprop(⌜False⌝)
        | some H' =>
          iprop(∃ hH : b.H_in = H',
            ⌜rv = .Ptr b.place.ptr ∧
              _root_.MiniRust.Ty.Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) =
                _root_.MiniRust.Ty.Ptr (.Ref .Immutable H'.semInterp.resolvedTy.pointee) ∧
              b.place.aligned = true ∧
              b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
              b.innerTy.hasBorrows = false ∧
              bridge.rel inner H' hres' (cast (ctx.carrier_ref ρ inner .Shared) (cast (by rw [h_out]) a_ret))
                (hH ▸ b.a_hi)⌝ ∗
            (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗ PlaceInboundsFor b.H_in b.place) := by
    have h_shr : (SymTy.ref ρ inner .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
    rw [ownCallValCore.eq_def]
    simp only [h_shr, hnb, Bool.not_true, Bool.not_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    cases popCallShrBind retCur ρ with | mk fst _ => cases fst <;> rfl
  rw [h_shr_eq, hpop_ret]
  dsimp only
  split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'
    have hH_eq : H' = H_in := by rw [hres] at h'; cases h'; rfl
    subst hH_eq
    isplitr; · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    iexists h_b_H
    isplitr
    · ipureintro
      refine ⟨hp.1, rfl, hp.2.1, by rw [h_b_in], by rw [h_b_in]; exact hnb, ?_⟩
      simpa using hp.2.2
    · isplitr; · iexact Haddr
      isplitl [Hshr]; · iexact Hshr
      iexact Hinb

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_ownCallRet_ref_inner_mut_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (info : InferredSigSlots)
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue)
    (b_ret : MutPlaceBind T GF Eff pc) (inner : SymTy)
    (H_in : HiTyRel T GF Eff pc) (hnb : inner.hasBorrows = false) (hres : env.resolve? inner = some H_in)
    (h_out : info.sig.output = .ref (.free 0) inner .Mut)
    (h_b_in : b_ret.innerTy = inner) (h_b_H : b_ret.H_in = H_in)
    (v_in : LLBCVal) (a_hi : H_in.HiTy)
    (hp : rv = .Ptr b_ret.place.ptr ∧ b_ret.place.aligned = true ∧
      bridge.rel inner H_in hres
        (cast (by rw [h_out]; exact ctx.carrier_ref (.free 0) inner .Mut) a_ret) a_hi) :
    (b_ret.loan ↦addr b_ret.place) ∗
      H_in.ownHiPlace γt b_ret.place a_hi v_in ∗
      PlaceInboundsFor H_in b_ret.place ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec
        { mutBinds := fun r => if r == .free 0 then [b_ret] else [] } γt a_ret rv := by
  let retCur : CallBindCursor T GF Eff pc := { mutBinds := fun r => if r == .free 0 then [b_ret] else [] }
  change _ ⊢@{IProp GF} OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv
  unfold OwnCallRet
  iintro ⟨#Haddr, Hown, #Hinb⟩
  iexists (.Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee))
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  have hpop_ret : popCallMutBind false retCur (.free 0) = (some b_ret, { mutBinds := fun _ => [] }) := by
    unfold popCallMutBind retCur
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    congr 2; funext r; split <;> simp_all
  have h_pop_congr :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂),
        HEq a₁ a₂ →
        popCallValBindsVal ctx opaqueSpec γt false τ₁ a₁ retCur =
          popCallValBindsVal ctx opaqueSpec γt false τ₂ a₂ retCur := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  have h_pop_eq :
      popCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret retCur =
        (true, ({ mutBinds := fun _ => [] } : CallBindCursor T GF Eff pc)) := by
    rw [h_pop_congr _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
        popCallValBindsVal_ref_mut_borrowFree ctx opaqueSpec γt false (.free 0) inner _ retCur hne0 hnb,
        hpop_ret]
  have h_core_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂),
        HEq a₁ a₂ →
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ a₁ rv
            (.Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee)) retCur =
          ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ a₂ rv
            (.Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee)) retCur := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  rw [h_pop_eq, h_core_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
      mem_ownCallValCore_ref_mut_borrowFree env ctx bridge opaqueSpec γt false (.free 0)
        inner _ rv _ retCur hne0 hnb, hpop_ret]
  dsimp only
  split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'
    have hH_eq : H' = H_in := by rw [hres] at h'; cases h'; rfl
    subst hH_eq
    isplitr; · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    iexists v_in, a_hi
    isplitr
    · ipureintro
      refine ⟨hp.1, rfl, hp.2.1, by rw [h_b_in], by rw [h_b_in]; exact hnb, h_b_H, ?_⟩
      simpa using hp.2.2
    · isplitr; · iexact Haddr
      isplitl [Hown]; · iexact Hown
      iexact Hinb

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem ownMutBindPlace_restore_slice_typeVar0 {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b : MutPlaceBind T GF Eff pc)
    {H_T : HiTyRel T GF Eff pc} (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hres_T : env.resolve? (.typeVar 0) = some H_T)
    (hb_nb : b.innerTy.hasBorrows = false)
    (hb_er : b.innerTy.eraseSlotTy = (SymTy.slice (.typeVar 0)).eraseSlotTy)
    (a_slot : ctx.carrier (.slice (.typeVar 0))) (a_hi : List H_T.HiTy) (v_in : LLBCVal)
    (hal : b.place.aligned = true)
    (hrel : bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized)
      (resolveSymHiTyRel?_slice_typeVar0 env hres_T hsized) a_slot a_hi)
    {shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)}
    {mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF}
    {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc} :
    (b.loan ↦addr b.place) ∗ (sliceHiTyRel H_T hsized).ownHiPlace γt b.place a_hi v_in ∗
      PlaceInboundsFor (sliceHiTyRel H_T hsized) b.place ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b (.slice (.typeVar 0)) a_slot shrPool mutNestedTicket opaqueSpec := by
  have hb_eq : b.innerTy = .slice (.typeVar 0) :=
    symTy_eq_slice_typeVar_of_eraseSlotTy_eq_hasBorrows_false hb_nb (by simpa [SymTy.eraseSlotTy] using hb_er)
  rcases b with ⟨b_inner, b_H, b_pl, b_ln, b_ty⟩
  dsimp only at hb_eq hb_er hal ⊢
  subst hb_eq
  have hres_sl := resolveSymHiTyRel?_slice_typeVar0 env hres_T hsized
  iintro ⟨Haddr, Hown, #Hinb⟩
  unfold OwnMutBindPlace; dsimp only
  split
  · rename_i H_b hres_b
    have hH_eq : H_b = sliceHiTyRel H_T hsized := by rw [hres_sl] at hres_b; cases hres_b; rfl
    subst hH_eq
    have he : (SymTy.slice (.typeVar 0)).eraseSlotTy = (SymTy.slice (.typeVar 0)).eraseSlotTy := rfl
    rw [dite_eq_left he]
    iexists v_in, a_hi
    isplitr; · ipureintro; exact ⟨hal, by simpa using hrel⟩
    isplitl [Haddr]; · iexact Haddr
    isplitl [Hown]; · iexact Hown
    iexact Hinb
  · rename_i hnone; rw [hres_sl] at hnone; cases hnone

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem uScalarHiTyRel_usize_hiOwnVal_iff (al : Align)
    (hsz : Target.validSize T (UIntTy.toMiniIntType T .Usize).size = true)
    (hal : (UIntTy.toMiniIntType T .Usize).align? T = some al)
    (γt : LLBCThreadId) (a : UScalar ((Target.ptrSize T).bytesNat * 8) .Usize) (mv : MrValue) :
    (uScalarHiTyRel (GF := GF) (Eff := Eff) pc .Usize al hsz hal).hiOwnVal γt a mv ⊣⊢@{IProp GF}
      ⌜mv = .Int a.val ∧ (IntType.usizeTy T).canRepresent a.val = true⌝ := by
  have hrep := _root_.Aeneas.HiRel.UScalar.toMiniIntType_canRepresent hal a
  exact (uScalarHiTyRel_hiOwnVal_iff pc .Usize al hsz hal γt a mv).trans
    (by
      isplit
      · iintro %h; ipureintro; exact ⟨h, hrep⟩
      · iintro %h; ipureintro; exact h.1)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_ownCallRetAndBacks_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (a_ret : ctx.carrier info.sig.output)
    (rv : MrValue) (hmut : info.sig.hasNonStaticMutSignature = false) :
    OwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt
        (cast (by simp [hmut]) a_ret) rv =
      iprop(OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv ∗
        ShrReturnWands opaqueSpec binds retCur γt) := by
  unfold OwnCallRetAndBacks
  split
  · rename_i ht; rw [hmut] at ht; cases ht
  · simp [cast_cast]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem sliceOwnHiPlace_val_eq_slice (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p_slice : MrPlace) (xs : List H_T.HiTy) (v : LLBCVal) :
    (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs v ⊢@{IProp GF}
      ∃ vs : List LLBCVal, ⌜v = .slice vs⌝ ∗
        (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs) := by
  cases v with
  | slice vs =>
    iintro H; iexists vs; isplitr; · ipureintro; rfl
    iexact H
  | _ =>
    iunfold HiTyRel.ownHiPlace; dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceOwnRel]
    iintro ⟨%hf, _⟩; exact False.elim hf

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_ownHiPlace_congr_H_slice {H₁ : HiTyRel T GF Eff pc} (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (h : H₁ = sliceHiTyRel H_T hsized)
    (γt : LLBCThreadId) (p : MrPlace) (a : H₁.HiTy) (v : LLBCVal) :
    let a_sl : List H_T.HiTy := cast (congrArg HiTyRel.HiTy h) a
    H₁.ownHiPlace γt p a v ⊢@{IProp GF}
      (sliceHiTyRel H_T hsized).ownHiPlace γt p a_sl v := by
  subst h; exact .rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_ownHiPlace_congr_H_slice_symm {H₁ : HiTyRel T GF Eff pc} (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (h : H₁ = sliceHiTyRel H_T hsized)
    (γt : LLBCThreadId) (p : MrPlace) (a : H₁.HiTy) (v : LLBCVal) :
    let a_sl : List H_T.HiTy := cast (congrArg HiTyRel.HiTy h) a
    (sliceHiTyRel H_T hsized).ownHiPlace γt p a_sl v ⊢@{IProp GF}
      H₁.ownHiPlace γt p a v := by
  subst h; exact .rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem ownMainSlotTuple_direct_singleton_mp {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ : RegionVar)
    (dirLen projLen nestLen : Nat)
    {projOrigAdtTys nestOrigTys : List SymTy}
    {projBinds : List (List (MutPlaceBind T GF Eff pc))}
    {nestBinds : List (MutPlaceBind T GF Eff pc)}
    {nestProjBinds : List (List (MutPlaceBind T GF Eff pc))}
    (hd1 : dirLen = 1) (hp0 : projLen = 0) (hn0 : nestLen = 0)
    (b : MutPlaceBind T GF Eff pc) (τ : SymTy) (x : ctx.carrier τ)
    {wirePred : Nat → (τ' : SymTy) → ctx.carrier τ' → IProp GF}
    {shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)}
    {mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF} :
    OwnMainSlotTuple env ctx bridge opaqueSpec γt ρ dirLen projLen nestLen
      projOrigAdtTys nestOrigTys [b] projBinds nestBinds nestProjBinds
      wirePred [⟨τ, x⟩] shrPool mutNestedTicket ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b τ x shrPool mutNestedTicket opaqueSpec := by
  subst hd1; subst hp0; subst hn0
  unfold OwnMainSlotTuple
  dsimp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    OwnMutBindSlotsExact]
  iintro ⟨⟨H, _⟩, _⟩
  iexact H

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem ownMutBindPlace_elim_typeVar {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b : MutPlaceBind T GF Eff pc) (vid : TypeVarId)
    {H_T : HiTyRel T GF Eff pc} (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hres_T : env.resolve? (.typeVar vid) = some H_T)
    (hb_in : b.innerTy = .typeVar vid)
    (a_slot : ctx.carrier (.typeVar vid))
    {shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)}
    {mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF}
    {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc} :
    OwnMutBindPlace env ctx bridge γt b (.typeVar vid) a_slot shrPool mutNestedTicket opaqueSpec ⊢@{IProp GF}
      ∃ (v_in : LLBCVal) (a_hi : H_T.HiTy),
        ⌜b.place.aligned = true ∧ bridge.rel (.typeVar vid) H_T hres_T a_slot a_hi⌝ ∗
        (b.loan ↦addr b.place) ∗
        H_T.ownHiPlace γt b.place a_hi v_in ∗
        live_place_inbounds T b.place (sliceElemSz H_T hsized) := by
  rcases b with ⟨b_inner, b_H, b_pl, b_ln, b_ty⟩
  dsimp only at hb_in ⊢; subst hb_in
  unfold OwnMutBindPlace; dsimp only
  split
  · rename_i H_b hres_b
    have hH_eq : H_b = H_T := by rw [hres_T] at hres_b; cases hres_b; rfl
    subst hH_eq
    have he : (SymTy.typeVar vid).eraseSlotTy = (SymTy.typeVar vid).eraseSlotTy := rfl
    rw [dite_eq_left he]
    iintro ⟨%v_in, %a_hi, %⟨hal, hrel⟩, Haddr, Hown, #Hinb⟩
    iexists v_in, a_hi
    isplitr; · ipureintro; exact ⟨hal, by simpa using hrel⟩
    isplitl [Haddr]; · iexact Haddr
    isplitl [Hown]; · iexact Hown
    iapply (placeInboundsFor_sized_live hsized); iexact Hinb
  · rename_i hnone; rw [hres_T] at hnone; cases hnone

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem slice_cast_closure1_app {A_in A_out B_in B_out F_back : Type}
    (h1 : (B_in → _root_.ITree.ITree (termE ⊕ₑ Eff) B_out) = F_back)
    (h2 : F_back = (A_in → _root_.ITree.ITree (termE ⊕ₑ Eff) A_out))
    (hIn : B_in = A_in) (hOut : B_out = A_out)
    (f : B_in → _root_.ITree.ITree (termE ⊕ₑ Eff) B_out) (a : A_in) :
    (cast h2 (cast h1 f)) a =
      cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hOut) (f (cast hIn.symm a)) := by
  subst hIn; subst hOut; rw [cast_cast]; rfl

abbrev sliceUsizeAl (T : Type) [Target T] : Align :=
  min ⟨(Target.ptrSize T).bytes.toNat.log2⟩ (Target.intMaxAlign T)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem sliceUsize_validSize (pc : ProgCtx T) :
    Target.validSize T (UIntTy.toMiniIntType T .Usize).size = true := by
  have htwf := pc.polyTysWf.target_wf
  unfold LLBC.Poly.TargetBasicWf at htwf; simp only [Bool.and_eq_true, beq_iff_eq] at htwf
  exact htwf.1.1.2

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem sliceUsize_align? (hptr8 : Target.ptrSize T = ⟨8⟩) :
    (UIntTy.toMiniIntType T .Usize).align? T = some (sliceUsizeAl T) := by
  have hpow : SpecInt.isPowerOfTwo (Target.ptrSize T).bytes = true := by rw [hptr8]; decide
  change (IntType.usizeTy T).align? T = some (sliceUsizeAl T)
  simp [IntType.usizeTy, IntType.align?, Align.fromBytes, hpow, sliceUsizeAl]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem resolveSymHiTyRel?_usize (hptr8 : Target.ptrSize T = ⟨8⟩) (env : HiTypeEnv T GF Eff pc) :
    env.resolve? (.scalar (.Integer (.Unsigned .Usize))) =
      some (uScalarHiTyRel pc .Usize (sliceUsizeAl T) (sliceUsize_validSize pc) (sliceUsize_align? hptr8)) := by
  dsimp only [HiTypeEnv.resolve?]
  rw [resolveSymHiTyRel?_uint]; unfold resolveUScalarHiTyRel?; dsimp only
  simp only [sliceUsize_validSize pc, ↓reduceDIte]
  split
  · next al' hal' => rw [sliceUsize_align? hptr8] at hal'; cases hal'; rfl
  · next hnone => rw [sliceUsize_align? hptr8] at hnone; cases hnone

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_arg_eq_mr_usize {hsz_u : Target.validSize T (UIntTy.toMiniIntType T .Usize).size = true}
    {hal_u : (UIntTy.toMiniIntType T .Usize).align? T = some (sliceUsizeAl T)}
    (hptr64 : (Target.ptrSize T).bytesNat * 8 = 64)
    (idx_raw : UScalar ((Target.ptrSize T).bytesNat * 8) .Usize) :
    ((Value.Int idx_raw.val : MrValue),
      (uScalarHiTyRel (GF := GF) (Eff := Eff) pc .Usize (sliceUsizeAl T) hsz_u hal_u).semInterp.resolvedTy.ty) =
    ((Value.Int (cast (congrArg (fun k => UScalar k .Usize) hptr64) idx_raw).val : MrValue),
      Ty.Int (IntType.usizeTy T)) := by
  rw [uscalar_cast_val hptr64 idx_raw, uScalarHiTyRel_resolvedTy]; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem slice_cast_itree_pure {A B : Type}
    (hIT : _root_.ITree.ITree (termE ⊕ₑ Eff) A = _root_.ITree.ITree (termE ⊕ₑ Eff) B)
    (hAB : A = B) (x : A) (y : B) (he : HEq x y) :
    cast hIT (Pure.pure x) = Pure.pure y := by
  subst hAB; cases he; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem slice_cast_itree_abort {A B : Type}
    (hIT : _root_.ITree.ITree (termE ⊕ₑ Eff) A = _root_.ITree.ITree (termE ⊕ₑ Eff) B)
    (hAB : A = B) :
    cast hIT (TermE.term .Abort) = TermE.term .Abort := by
  subst hAB; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_popCallShrBind_2arg_eq {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc}
    {γt : LLBCThreadId} {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info)
    {τ₀ : SymTy} {a₀ : ctx.carrier τ₀}
    {a₁ : ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))}
    {b : ShrPlaceBind T GF Eff pc} {cur₁ : CallBindCursor T GF Eff pc}
    (hstep1 : popCallValBindsVal ctx opaqueSpec γt false τ₀ a₀ binds.toCursor = (true, cur₁))
    (hpop : popCallShrBind binds.toCursor (.free 0) = (some b, cur₁))
    (hpop_ok :
      let (ok₁, c₁) := popCallValBindsVal ctx opaqueSpec γt false τ₀ a₀ binds.toCursor
      let (ok₂, c₂) := popCallValBindsVal ctx opaqueSpec γt false (.scalar (.Integer (.Unsigned .Usize))) a₁ c₁
      ok₁ = true ∧ ok₂ = true ∧ ∀ ρ, c₂.mutBinds ρ = [] ∧ c₂.nestedMutBinds ρ = [] ∧
        c₂.shrBinds ρ = [] ∧ c₂.compoundShrBinds ρ = [] ∧
        c₂.projMutBinds ρ = [] ∧ c₂.nestedProjMutBinds ρ = []) :
    binds.shrBinds (.free 0) = [b] ∧ binds.compoundShrBinds (.free 0) = [] := by
  have hb_u : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hpop_u : popCallValBindsVal ctx opaqueSpec γt false (.scalar (.Integer (.Unsigned .Usize))) a₁ cur₁ = (true, cur₁) :=
    popCallValBindsVal_borrowFree ctx opaqueSpec γt false _ a₁ cur₁ hb_u
  rw [hstep1] at hpop_ok; dsimp only at hpop_ok
  rw [hpop_u] at hpop_ok; dsimp only at hpop_ok
  have hrem0 := hpop_ok.2.2 (.free 0)
  unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
  cases hs : binds.shrBinds (.free 0) with
  | nil => rw [hs] at hpop; cases hpop
  | cons b' tl =>
    rw [hs] at hpop; dsimp only at hpop; injection hpop with hb' hcur₁
    have htl := hrem0.2.2.1; rw [← hcur₁] at htl
    simp only [beq_self_eq_true, ↓reduceIte] at htl
    have hcomp := hrem0.2.2.2.1; rw [← hcur₁] at hcomp
    cases hb'; subst htl; exact ⟨rfl, hcomp⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_popCallMutBind_2arg_eq {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc}
    {γt : LLBCThreadId} {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info)
    {τ₀ : SymTy} {a₀ : ctx.carrier τ₀}
    {a₁ : ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))}
    {b : MutPlaceBind T GF Eff pc} {cur₁ : CallBindCursor T GF Eff pc}
    (hstep1 : popCallValBindsVal ctx opaqueSpec γt false τ₀ a₀ binds.toCursor = (true, cur₁))
    (hpop : popCallMutBind false binds.toCursor (.free 0) = (some b, cur₁))
    (hpop_ok :
      let (ok₁, c₁) := popCallValBindsVal ctx opaqueSpec γt false τ₀ a₀ binds.toCursor
      let (ok₂, c₂) := popCallValBindsVal ctx opaqueSpec γt false (.scalar (.Integer (.Unsigned .Usize))) a₁ c₁
      ok₁ = true ∧ ok₂ = true ∧ ∀ ρ, c₂.mutBinds ρ = [] ∧ c₂.nestedMutBinds ρ = [] ∧
        c₂.shrBinds ρ = [] ∧ c₂.compoundShrBinds ρ = [] ∧
        c₂.projMutBinds ρ = [] ∧ c₂.nestedProjMutBinds ρ = []) :
    binds.mutBinds (.free 0) = [b] ∧
    binds.nestedMutBinds (.free 0) = [] ∧
    binds.shrBinds (.free 0) = [] ∧
    binds.compoundShrBinds (.free 0) = [] ∧
    binds.projMutBinds (.free 0) = [] ∧
    binds.nestedProjMutBinds (.free 0) = [] := by
  have hb_u : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hpop_u : popCallValBindsVal ctx opaqueSpec γt false (.scalar (.Integer (.Unsigned .Usize))) a₁ cur₁ = (true, cur₁) :=
    popCallValBindsVal_borrowFree ctx opaqueSpec γt false _ a₁ cur₁ hb_u
  rw [hstep1] at hpop_ok; dsimp only at hpop_ok
  rw [hpop_u] at hpop_ok; dsimp only at hpop_ok
  have hrem0 := hpop_ok.2.2 (.free 0)
  have hf1 := popCallMutBind_false_fields hpop
  refine ⟨?_,
    (congrFun hf1.1 (.free 0)).symm.trans hrem0.2.1,
    (congrFun hf1.2.1 (.free 0)).symm.trans hrem0.2.2.1,
    (congrFun hf1.2.2.1 (.free 0)).symm.trans hrem0.2.2.2.1,
    (congrFun hf1.2.2.2.1 (.free 0)).symm.trans hrem0.2.2.2.2.1,
    (congrFun hf1.2.2.2.2 (.free 0)).symm.trans hrem0.2.2.2.2.2⟩
  unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
  cases hlist : binds.mutBinds (.free 0) with
  | nil => rw [hlist] at hpop; cases hpop
  | cons b' tl =>
    rw [hlist] at hpop; dsimp only at hpop; injection hpop with hb'_s hcur₁; injection hb'_s with hb'
    have htl_nil : tl = [] := by
      have h0 := hrem0.1; rw [← hcur₁] at h0; simp only [beq_self_eq_true, ↓reduceIte] at h0; exact h0
    subst hb'; subst htl_nil; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem slice_pair_cast_unpack {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    {info : InferredSigSlots} (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hnt : 0 < fd.generics.numTypes) (hadt : hvalid.ctx.adtMap = adtMap)
    (inner : SymTy) (rk : RefKind)
    (hsigIn : info.sig.inputs = [.ref (.free 0) inner rk, .scalar (.Integer (.Unsigned .Usize))])
    (_hcar_adt : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts inner adtMap =
      List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
    (hcar_ctx : hvalid.ctx.carrier inner = List (hvalid.ctx.carrier (.typeVar 0)))
    (hsz_u : Target.validSize T (UIntTy.toMiniIntType T .Usize).size = true)
    (hal_u : (UIntTy.toMiniIntType T .Usize).align? T = some (sliceUsizeAl T))
    (hres_u : hvalid.env.resolve? (.scalar (.Integer (.Unsigned .Usize))) =
      some (uScalarHiTyRel pc .Usize (sliceUsizeAl T) hsz_u hal_u))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (idx_raw : UScalar ((Target.ptrSize T).bytesNat * 8) .Usize)
    (hrel_idx : hvalid.bridge.rel (.scalar (.Integer (.Unsigned .Usize)))
      (uScalarHiTyRel pc .Usize (sliceUsizeAl T) hsz_u hal_u) hres_u
      (cast (by rw [hsigIn]; rfl) binds.a_args :
        hvalid.ctx.carrier (.ref (.free 0) inner rk) ×
        hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).2 idx_raw)
    (h_adt_pair : ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64)) :
    let pair_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64 :=
      cast h_adt_pair (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
    cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1 =
      cast hcar_ctx
        (cast (hvalid.ctx.carrier_ref (.free 0) inner rk)
          (cast (by rw [hsigIn]; rfl) binds.a_args :
            hvalid.ctx.carrier (.ref (.free 0) inner rk) ×
            hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).1) ∧
    cast (congrArg (fun k => UScalar k .Usize) hvalid.bridge.hptr64) idx_raw = pair_l1.2 := by
  have h_ctx_pair :
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
      (hvalid.ctx.carrier (.ref (.free 0) inner rk) ×
       hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))) := by rw [hsigIn]; rfl
  have h_comp1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) = hvalid.ctx.carrier (.ref (.free 0) inner rk) := by
    rw [hvalid.ctx.carrier_ref, hcar_ctx, mem_carrier_typeVar hvalid.ctx hnt]
  have h_comp2 : Usize64 = hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) := by
    unfold PolyTyCtx.carrier; rw [hadt, slice_evalHiCarrier_usize_adt]
  let pair_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64 :=
    cast h_adt_pair (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
  have hc_pair := mem_cast_prod_compat h_adt_pair
    ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair) h_comp1 h_comp2
    (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
  refine ⟨?_, ?_⟩
  · have h1 := hc_pair.1
    have he1 : HEq (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1)
        (cast h_comp1 pair_l1.1) := (cast_heq _ _).trans (cast_heq _ _).symm
    have he2 : HEq (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
          (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).1
        (cast hcar_ctx (cast (hvalid.ctx.carrier_ref (.free 0) inner rk)
          (cast (by rw [hsigIn]; rfl) binds.a_args :
            hvalid.ctx.carrier (.ref (.free 0) inner rk) ×
            hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).1)) := by
      have h_p_eq :
          (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
            (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).1 =
          (cast (by rw [hsigIn]; rfl) binds.a_args :
            hvalid.ctx.carrier (.ref (.free 0) inner rk) ×
            hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).1 := by rw [cast_cast]
      rw [h_p_eq]; exact (cast_heq _ _).symm.trans (cast_heq _ _).symm
    exact eq_of_heq (he1.trans ((heq_of_eq h1).trans he2))
  · apply usize64_eq_of_val_eq
    rw [uscalar_cast_val hvalid.bridge.hptr64 idx_raw]
    have hrel_v := (hvalid.bridge.rel_uint .Usize (sliceUsizeAl T) hsz_u hal_u hres_u _ _).mp hrel_idx
    have h2 := hc_pair.2
    have hp2_eq :
        (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
          (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).2 =
        (cast (by rw [hsigIn]; rfl) binds.a_args :
          hvalid.ctx.carrier (.ref (.free 0) inner rk) ×
          hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).2 := by rw [cast_cast]
    have h_c_eq : cast (hvalid.ctx.carrier_uint .Usize)
        (cast (by rw [hsigIn]; rfl) binds.a_args :
          hvalid.ctx.carrier (.ref (.free 0) inner rk) ×
          hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).2 = pair_l1.2 := by
      apply eq_of_heq
      exact (cast_heq _ _).trans ((heq_of_eq hp2_eq.symm).trans ((heq_of_eq h2.symm).trans (cast_heq _ _)))
    rw [← hrel_v, h_c_eq]

end SliceHighLevelHelpers

/-! ### 3.1 `<[T]>::len` (`aeneasPolyFnSpec` & `ExternFunCharon`) -/

section SliceLenSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Symbolic signature for `<[T]>::len<'a>(&'a [T]) -> usize`. -/
def sliceLenSig : SymFunSig where
  regions  := [.free 0]
  inputs   := [.ref (.free 0) (.slice (.typeVar 0)) .Shared]
  output   := .scalar (.Integer (.Unsigned .Usize))
  outlives := []

theorem sliceLenSig_hasNonStaticMut : sliceLenSig.hasNonStaticMutSignature = false := by
  unfold SymFunSig.hasNonStaticMutSignature SymFunSig.activeRegions
  simp [sliceLenSig, SymTy.hasMutBorrowIn.eq_def]

/-- Layer-1 polymorphic `ITree` model for `<[T]>::len(&[T]) -> usize`. -/
noncomputable def sliceLenPolyITreeModel {krate : Crate} (fd : FunDecl)
    (adtMap : AdtCarrierMap) (aliasFuel : Nat)
    (hnt : 0 < fd.generics.numTypes)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = sliceLenSig) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts a_args =>
    let xs : List (tyCarriers ⟨0, hnt⟩) :=
      cast (by
        dsimp only [ParamTuple]
        rw [hinf]; dsimp only
        rw [hsig]; dsimp only [sliceLenSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
          mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt]) a_args
    cast (by
      dsimp only [ReturnAndBackTuple]
      rw [hinf]; dsimp only
      rw [hsig, sliceLenSig_hasNonStaticMut]
      simp only [Bool.false_eq_true, ↓reduceIte, sliceLenSig]
      rw [slice_evalHiCarrier_usize_adt])
      (slice_len_itree (Eff := Eff) (layouts ⟨0, hnt⟩) xs)

/-- Lift `sliceLenLFnSpec` cleanly into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem sliceLen_aeneasPolyFnSpec_of_core
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = sliceLenSig)
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hSliceInb : ∀ p, PlaceInboundsFor (sliceHiTyRel H_T hsized) p ⊢@{IProp GF}
      SlicePlaceInboundsFor (sliceElemSz H_T hsized) p)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function) (hargs_fn : ∃ a0, func.args = [a0])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (q : Qp) (p_slice : MrPlace) (xs : List H_T.HiTy) (ws : List H_T.ShrWit)
        (us : List LLBCVal) (Ψ : Usize64 → IProp GF),
      lfn_wp pc TermPost func (sliceLenLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (sliceLenPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig) binds hadt opaqueSpec) := by
  have hnoMut : info.sig.hasNonStaticMutSignature = false := by rw [hsig]; exact sliceLenSig_hasNonStaticMut
  have hsigIn : info.sig.inputs = [.ref (.free 0) (.slice (.typeVar 0)) .Shared] := by rw [hsig]; rfl
  have hsigOut : info.sig.output = .scalar (.Integer (.Unsigned .Usize)) := by rw [hsig]; rfl
  have hact : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hres_sl : hvalid.env.resolve? (.slice (.typeVar 0)) = some (sliceHiTyRel H_T hsized) :=
    resolveSymHiTyRel?_slice_typeVar0 hvalid.env hres_T hsized
  have hb_sl : (SymTy.slice (.typeVar 0)).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTy.hasBorrows.eq_def]
  have htwf := pc.polyTysWf.target_wf
  unfold LLBC.Poly.TargetBasicWf at htwf
  simp only [Bool.and_eq_true, beq_iff_eq] at htwf
  have hsz_u : Target.validSize T (UIntTy.toMiniIntType T .Usize).size = true := by
    change Target.validSize T (IntType.usizeTy T).size = true
    exact htwf.1.1.2
  have hpow_u : SpecInt.isPowerOfTwo (Target.ptrSize T).bytes = true := by
    rw [hptr8]; decide
  let al_u : Align := min ⟨(Target.ptrSize T).bytes.toNat.log2⟩ (Target.intMaxAlign T)
  have hal_u : (UIntTy.toMiniIntType T .Usize).align? T = some al_u := by
    change (IntType.usizeTy T).align? T = some al_u
    simp [IntType.usizeTy, IntType.align?, Align.fromBytes, hpow_u, al_u]
  have hres_u : hvalid.env.resolve? (.scalar (.Integer (.Unsigned .Usize))) =
      some (uScalarHiTyRel pc .Usize al_u hsz_u hal_u) := by
    dsimp only [HiTypeEnv.resolve?]
    rw [resolveSymHiTyRel?_uint]
    unfold resolveUScalarHiTyRel?
    dsimp only; simp only [hsz_u, ↓reduceDIte]
    split
    · next al' hal' => rw [hal_u] at hal'; cases hal'; rfl
    · next hnone => rw [hal_u] at hnone; cases hnone
  have hb_u : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_1 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref (.free 0) (.slice (.typeVar 0)) .Shared) hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %hargs_eq, %hpop_ok, Harg⟩
  subst hargs_eq
  cases hpop : popCallShrBind binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (slice_ownCallValCore_ref_shr_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.slice (.typeVar 0)) _ mv0 ty0 binds.toCursor cur₁ hb_sl hpop) $$ Harg with %hf
      exact False.elim hf
    | some b =>
      icases (slice_ownCallValCore_ref_shr_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.slice (.typeVar 0)) _ mv0 ty0 binds.toCursor cur₁ b hb_sl hpop hres_sl) $$ Harg with
        ⟨%hH, %⟨hmv, hty_mr, hal_b, her_b, hrel_sl⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
      subst hmv; subst hty_mr
      have hshr_comp : binds.shrBinds (.free 0) = [b] ∧ binds.compoundShrBinds (.free 0) = [] := by
        rw [popCallValBindsVal_ref_shr_borrowFree _ _ _ _ _ _ _ _ hb_sl, hpop] at hpop_ok
        have hrem0 := hpop_ok.2 (.free 0)
        unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
        cases hs : binds.shrBinds (.free 0) with
        | nil => rw [hs] at hpop; cases hpop
        | cons b' tl =>
          rw [hs] at hpop; dsimp only at hpop; injection hpop with hb' hcur₁
          have htl := hrem0.2.2.1; rw [← hcur₁] at htl
          simp only [beq_self_eq_true, ↓reduceIte] at htl
          have hcomp := hrem0.2.2.2.1; rw [← hcur₁] at hcomp
          cases hb'; subst htl; exact ⟨rfl, hcomp⟩
      obtain ⟨hshr_eq, hcomp_eq⟩ := hshr_comp
      have hinb_b_conv :
          PlaceInboundsFor b.H_in b.place ⊢@{IProp GF}
            SlicePlaceInboundsFor (sliceElemSz H_T hsized) b.place :=
        (by rw [hH] : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF} PlaceInboundsFor (sliceHiTyRel H_T hsized) b.place).trans
          (hSliceInb b.place)
      let a_hi_sl : List H_T.HiTy := cast (congrArg HiTyRel.HiTy hH) b.a_hi
      let w_sl : List H_T.ShrWit := cast (congrArg HiTyRel.ShrWit hH) b.w
      icases (slice_shrHiPlace_congr_H_slice H_T hsized hH γt b.q b.place b.a_hi b.w b.u) $$ Hshr_b with Hshr_b'
      icases hinb_b_conv $$ Hinb_b with #Hinb_sl
      icases (sliceShrHiPlace_val_eq_slice H_T hsized γt b.q b.place a_hi_sl w_sl b.u) $$ Hshr_b' with
        ⟨%us_b, %hu_b, Hshr_b'⟩
      icases slice_shrHiPlace_pure_meta H_T hsized γt b.q b.place a_hi_sl w_sl us_b $$ Hshr_b' with
        ⟨%⟨_, _, hsp_b⟩, Hshr_b'⟩
      icases slicePlaceInboundsFor_elim (sliceElemSz H_T hsized) b.place a_hi_sl.length hsp_b.1 $$ Hinb_sl with
        ⟨#Hinb_sz, _⟩
      have hrel_sl' : hvalid.bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized) hres_sl
          (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
            (cast (by rw [hsigIn]; rfl) binds.a_args)) a_hi_sl := by
        have h_rec_heq : ∀ {H₁ H₂ : HiTyRel T GF Eff pc} (h : H₁ = H₂) (a : H₁.HiTy),
            HEq (h ▸ a) a := fun h a => by subst h; rfl
        have h_eq : @Eq ((sliceHiTyRel H_T hsized).HiTy) (hH ▸ b.a_hi) a_hi_sl :=
          eq_of_heq ((h_rec_heq hH b.a_hi).trans (cast_heq _ _).symm)
        exact (congrArg (hvalid.bridge.rel _ _ hres_sl _) h_eq).mp hrel_sl
      have hrel_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T)
          (cast (hvalid.ctx.carrier_slice (.typeVar 0))
            (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
              (cast (by rw [hsigIn]; rfl) binds.a_args)))
          a_hi_sl :=
        (hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl _ _).mp hrel_sl'
      have h_adt_len :
          ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) := by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [sliceLenSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
          mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt]
      have hlen_l1 :
          (cast h_adt_len (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
              List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)).length =
          a_hi_sl.length := by
        have h := hrel_f2.length_eq
        have heq_l :
            (cast h_adt_len (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
                List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)).length =
            (cast (hvalid.ctx.carrier_slice (.typeVar 0))
              (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
                (cast (by rw [hsigIn]; rfl) binds.a_args))).length := by
          have hsub : ∀ {A B : Type} (hAB : A = B) (x : List A) (y : List B),
              HEq x y → x.length = y.length := fun hAB x y he => by subst hAB; cases he; rfl
          refine hsub (mem_carrier_typeVar hvalid.ctx hnt).symm _ _ ?_
          have he1 : HEq
              (cast h_adt_len (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))
              binds.a_args :=
            (cast_heq _ _).trans (cast_heq _ _)
          have he2 : HEq binds.a_args
              (cast (hvalid.ctx.carrier_slice (.typeVar 0))
                (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
                  (cast (by rw [hsigIn]; rfl) binds.a_args))) :=
            ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).symm
          exact he1.trans he2
        exact heq_l.trans h
      have hcan : (IntType.usizeTy T).canRepresent (Int.ofNat a_hi_sl.length) = true := hsp_b.2.2.2.2
      have hlt_64 : a_hi_sl.length < 2 ^ 64 := (usizeTy_canRepresent_iff_lt hptr8 a_hi_sl.length).mp hcan
      obtain ⟨n_len, hn_some, hn_val, hn_toNat⟩ := usize64_ofNat?_some_of_lt hlt_64
      let a_out0 : hvalid.ctx.carrier info.sig.output :=
        cast (by
          rw [hsigOut]
          exact (slice_evalHiCarrier_usize_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap).symm.trans
            (congrFun (mem_carrier_adtMap_eq hvalid hadt) (.scalar (.Integer (.Unsigned .Usize))))) n_len
      let res_val :
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) :=
        cast (by simp [hnoMut]) a_out0
      have hit_eq :
          (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (sliceLenPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
            pure res_val := by
        unfold sliceLenPolyITreeModel slice_len_itree
        have h_ofN : UScalar.ofNat? 64 .Usize
            (cast h_adt_len (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) :
                List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)).length = some n_len := by
          rw [hlen_l1]; exact hn_some
        dsimp only
        rw [h_ofN]; dsimp only
        rw [cast_cast]
        have h_cast_it : ∀ {A B : Type}
            (hIT : _root_.ITree.ITree (termE ⊕ₑ Eff) A = _root_.ITree.ITree (termE ⊕ₑ Eff) B)
            (hAB : A = B) (x : A) (y : B),
            HEq x y → cast hIT (Pure.pure x) = Pure.pure y := by
          intro A B hIT hAB x y he; subst hAB; cases he; rfl
        have h_ty_it :
            Usize64 =
            (if info.sig.hasNonStaticMutSignature then
              hvalid.ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
            else hvalid.ctx.carrier info.sig.output) := by
          rw [hnoMut, hsigOut]
          exact (slice_evalHiCarrier_usize_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap).symm.trans
            (congrFun (mem_carrier_adtMap_eq hvalid hadt) (.scalar (.Integer (.Unsigned .Usize))))
        refine h_cast_it _ h_ty_it n_len res_val ?_
        dsimp only [res_val, a_out0]
        exact (cast_heq _ n_len).symm.trans (cast_heq _ _).symm
      irevert Hwp; dsimp only; rw [hit_eq, wpWith_pure]; iintro Hwp
      iapply threadWP_fupd
      imod Hwp with Hψ
      imodintro
      ihave Hsl_wp := Hcore $$ %b.q %b.place %a_hi_sl %w_sl %us_b %(fun n => iprop(⌜n = n_len⌝ ∗ binds.Ψ res_val))
      rcases hargs_fn with ⟨a0, hfloc_eq⟩
      irevert Hargs; rw [hfloc_eq]; iintro Hargs
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩ <;> simp at hlen_ap
      irevert Hargs; rw [← hfloc_eq]; iintro Hargs
      iapply Hsl_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([arg_ptr])
        %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee))])
        %callee_ret_ty [] [Hshr_b' Hpool_u Hψ Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold sliceLenLFnSpec
          isplitr; · ipureintro; exact ⟨rfl, hsp_b.1, hsp_b.2.1⟩
          isplitl [Hpool_u]; · iexact Hpool_u
          isplitl [Hshr_b']; · iexact Hshr_b'
          isplitr; · iexact Hinb_sz
          rw [slice_len_itree, hn_some, wpWith_pure]
          imodintro; isplitr; · ipureintro; rfl
          iexact Hψ
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold sliceLenLFnSpec at Hpost
        icases Hpost with ⟨%n_out, %⟨hrv, _, hn_out_v⟩, Hpool_u', Hshr_out, _, _, Hψ⟩
        let retCur : CallBindCursor T GF Eff pc := {}
        iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hshr_out Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
            iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
            isplitl [Hψ]; · iexact Hψ
            isplitl [Hpool_u']; · iexact Hpool_u'
            dsimp only [res_val]
            rw [slice_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ _ _ hnoMut]
            isplitr
            · let n_hi : UScalar ((Target.ptrSize T).bytesNat * 8) .Usize :=
                cast (congrArg (fun k => UScalar k .Usize) hvalid.bridge.hptr64.symm) n_len
              have h_rel_u : hvalid.bridge.rel (.scalar (.Integer (.Unsigned .Usize)))
                  (uScalarHiTyRel pc .Usize al_u hsz_u hal_u) hres_u
                  (cast (by rw [hsigOut]) a_out0) n_hi := by
                rw [hvalid.bridge.rel_uint .Usize al_u hsz_u hal_u hres_u]
                dsimp only [n_hi]; rw [uscalar_cast_val hvalid.bridge.hptr64.symm n_len]
                have h_cv : (cast (hvalid.ctx.carrier_uint .Usize)
                    (cast (by rw [hsigOut]) a_out0)).val = n_len.val := by
                  have h_eq : cast (hvalid.ctx.carrier_uint .Usize) (cast (by rw [hsigOut]) a_out0) = n_len := by
                    apply eq_of_heq; dsimp only [a_out0]
                    exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))
                  rw [h_eq]
                exact h_cv
              iapply (mem_ownCallRet_borrowFree hvalid.env hvalid.ctx hvalid.bridge opaqueSpec {} γt _ rv
                (.scalar (.Integer (.Unsigned .Usize))) hsigOut hb_u hres_u (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) n_hi h_rel_u)
              iapply (uScalarHiTyRel_usize_hiOwnVal_iff al_u hsz_u hal_u γt n_hi rv).mpr
              ipureintro
              dsimp only [n_hi]; rw [uscalar_cast_val hvalid.bridge.hptr64.symm n_len]
              exact ⟨by rw [hrv, hn_toNat], hn_toNat ▸ hcan⟩
            · iapply (ShrReturnWands_of_noCompound binds retCur γt (by
                intro ρ hρ; rw [hact, List.mem_singleton] at hρ; subst hρ; exact hcomp_eq))
              rw [hact]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro _; rw [hshr_eq]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              isplitr; · iexact Haddr_b
              have hshr_back_conv :
                  (sliceHiTyRel H_T hsized).shrHiPlace γt b.q b.place a_hi_sl w_sl (.slice us_b) ⊢@{IProp GF}
                    b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
                rw [hu_b]
                exact slice_shrHiPlace_congr_H_slice_symm H_T hsized hH γt b.q b.place b.a_hi b.w (.slice us_b)
              iapply hshr_back_conv $$ Hshr_out
          · iexact Hpool'

/-- Canonical `ExternFunCharon` builder for `<[T]>::len`. -/
noncomputable def mkSliceLenExternFunCharon
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat) (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = sliceLenSig) (hnt : 0 < fd.generics.numTypes)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (fnName : FnName) (mfn : MiniRust.Function)
          (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (q : Qp) (p_slice : MrPlace) (xs : List H_T.HiTy) (ws : List H_T.ShrWit)
          (us : List LLBCVal) (Ψ : Usize64 → IProp GF),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T⌝ -∗
          lfn_wp pc TermPost mfn (sliceLenLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (_hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        ∃ (H_T : HiTyRel T GF Eff pc) (_hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (a0 : LocalName),
          hvalid.env.resolve? (.typeVar 0) = some H_T ∧
          mfn.args = [a0]) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := sliceLenPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_T, hsized, a0, hres_T, hargs_fn⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (sliceLen_aeneasPolyFnSpec_of_core hptr8 MSpecs TermPost hvalid info hinf hsig hnt hadt
      hres_T hsized (placeInboundsFor_slice_to_slicePlaceInboundsFor H_T hsized)
      binds mfn ⟨a0, hargs_fn⟩ fnEnv.opaqueSpec)
    iintro %q %p_slice %xs %ws %us %Ψ
    ihave Hc := hCore $$ [Hsglob Hspecs]
    · isplitr; · iexact Hsglob
      iexact Hspecs
    iapply Hc $$ %hvalid %hinst %fnName %mfn %H_T %hsized %q %p_slice %xs %ws %us %Ψ []
    ipureintro; exact ⟨hkey, hfn, hres_T⟩

end SliceLenSection

/-! ### 3.2 `<[T]>::index` & `<[T]>::index_mut` (`aeneasPolyFnSpec` & `ExternFunCharon`) -/

section SliceIndexSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Symbolic signature for `<[T]>::index<'a>(&'a [T], usize) -> &'a T`. -/
def sliceIndexShrSig : SymFunSig where
  regions  := [.free 0]
  inputs   := [.ref (.free 0) (.slice (.typeVar 0)) .Shared, .scalar (.Integer (.Unsigned .Usize))]
  output   := .ref (.free 0) (.typeVar 0) .Shared
  outlives := []

theorem sliceIndexShrSig_hasNonStaticMut : sliceIndexShrSig.hasNonStaticMutSignature = false := by
  unfold SymFunSig.hasNonStaticMutSignature SymFunSig.activeRegions
  simp [sliceIndexShrSig, SymTy.hasMutBorrowIn.eq_def]

/-- Layer-1 polymorphic `ITree` model for `<[T]>::index(&[T], usize) -> &T`. -/
noncomputable def sliceIndexShrPolyITreeModel {krate : Crate} (fd : FunDecl)
    (adtMap : AdtCarrierMap) (aliasFuel : Nat)
    (hnt : 0 < fd.generics.numTypes)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = sliceIndexShrSig) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals _ dicts a_args =>
    let pair : List (tyCarriers ⟨0, hnt⟩) × Usize64 :=
      cast (by
        dsimp only [ParamTuple]
        rw [hinf]; dsimp only
        rw [hsig]; dsimp only [sliceIndexShrSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
          mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt,
          slice_evalHiCarrier_usize_adt]) a_args
    cast (by
      dsimp only [ReturnAndBackTuple]
      rw [hinf]; dsimp only
      rw [hsig, sliceIndexShrSig_hasNonStaticMut]
      simp only [Bool.false_eq_true, ↓reduceIte, sliceIndexShrSig]
      rw [mem_evalHiCarrier_ref_adt,
        mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt])
      (slice_index_shr_itree (Eff := Eff) pair.1 pair.2)

/-- Lift `sliceIndexShrLFnSpec` cleanly into `OwnStateSpecs.aeneasPolyFnSpec`
    (covering both in-bounds element focus + wand and out-of-bounds `Abort`). -/
theorem sliceIndexShr_aeneasPolyFnSpec_of_core
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = sliceIndexShrSig)
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hSliceInb : ∀ p, PlaceInboundsFor (sliceHiTyRel H_T hsized) p ⊢@{IProp GF}
      SlicePlaceInboundsFor (sliceElemSz H_T hsized) p)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function) (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (q : Qp) (p_slice : MrPlace) (xs : List H_T.HiTy) (ws : List H_T.ShrWit)
        (us : List LLBCVal) (idx : Usize64) (Ψ : H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func (sliceIndexShrLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us idx Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (sliceIndexShrPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig) binds hadt opaqueSpec) := by
  have hnoMut : info.sig.hasNonStaticMutSignature = false := by rw [hsig]; exact sliceIndexShrSig_hasNonStaticMut
  have hsigIn : info.sig.inputs = [.ref (.free 0) (.slice (.typeVar 0)) .Shared, .scalar (.Integer (.Unsigned .Usize))] := by
    rw [hsig]; rfl
  have hsigOut : info.sig.output = .ref (.free 0) (.typeVar 0) .Shared := by rw [hsig]; rfl
  have hact : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hres_sl : hvalid.env.resolve? (.slice (.typeVar 0)) = some (sliceHiTyRel H_T hsized) :=
    resolveSymHiTyRel?_slice_typeVar0 hvalid.env hres_T hsized
  have hb_sl : (SymTy.slice (.typeVar 0)).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTy.hasBorrows.eq_def]
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have htwf := pc.polyTysWf.target_wf
  unfold LLBC.Poly.TargetBasicWf at htwf
  simp only [Bool.and_eq_true, beq_iff_eq] at htwf
  have hsz_u : Target.validSize T (UIntTy.toMiniIntType T .Usize).size = true := by
    change Target.validSize T (IntType.usizeTy T).size = true; exact htwf.1.1.2
  have hpow_u : SpecInt.isPowerOfTwo (Target.ptrSize T).bytes = true := by rw [hptr8]; decide
  let al_u : Align := min ⟨(Target.ptrSize T).bytes.toNat.log2⟩ (Target.intMaxAlign T)
  have hal_u : (UIntTy.toMiniIntType T .Usize).align? T = some al_u := by
    change (IntType.usizeTy T).align? T = some al_u
    simp [IntType.usizeTy, IntType.align?, Align.fromBytes, hpow_u, al_u]
  have hres_u : hvalid.env.resolve? (.scalar (.Integer (.Unsigned .Usize))) =
      some (uScalarHiTyRel pc .Usize al_u hsz_u hal_u) := by
    dsimp only [HiTypeEnv.resolve?]
    rw [resolveSymHiTyRel?_uint]; unfold resolveUScalarHiTyRel?; dsimp only; simp only [hsz_u, ↓reduceDIte]
    split
    · next al' hal' => rw [hal_u] at hal'; cases hal'; rfl
    · next hnone => rw [hal_u] at hnone; cases hnone
  have hb_u : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre
  iunfold aeneasSigFnSpec at Hpre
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
        ⟨%hH, %⟨hmv0, hty0, hal_b, her_b, hrel_sl⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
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
        ⟨%idx_raw, %⟨hty1, hrel_idx⟩, Hown_idx⟩
      subst hty1
      icases (uScalarHiTyRel_usize_hiOwnVal_iff al_u hsz_u hal_u γt idx_raw mv1).mp $$ Hown_idx with ⟨%hmv1, _⟩
      subst hmv1
      let a_hi_sl : List H_T.HiTy := cast (congrArg HiTyRel.HiTy hH) b.a_hi
      let w_sl : List H_T.ShrWit := cast (congrArg HiTyRel.ShrWit hH) b.w
      have hinb_b_conv :
          PlaceInboundsFor b.H_in b.place ⊢@{IProp GF}
            SlicePlaceInboundsFor (sliceElemSz H_T hsized) b.place :=
        (by rw [hH] : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF} PlaceInboundsFor (sliceHiTyRel H_T hsized) b.place).trans
          (hSliceInb b.place)
      icases (slice_shrHiPlace_congr_H_slice H_T hsized hH γt b.q b.place b.a_hi b.w b.u) $$ Hshr_b with Hshr_b'
      icases hinb_b_conv $$ Hinb_b with #Hinb_sl
      icases (sliceShrHiPlace_val_eq_slice H_T hsized γt b.q b.place a_hi_sl w_sl b.u) $$ Hshr_b' with
        ⟨%us_b, %hu_b, Hshr_b'⟩
      icases slice_shrHiPlace_pure_meta H_T hsized γt b.q b.place a_hi_sl w_sl us_b $$ Hshr_b' with
        ⟨%⟨hwlen, hus_len, hsp_b⟩, Hshr_b'⟩
      icases slicePlaceInboundsFor_elim (sliceElemSz H_T hsized) b.place a_hi_sl.length hsp_b.1 $$ Hinb_sl with
        ⟨#Hinb_sz, %haddr_b⟩
      have h_adt_pair :
          ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64) := by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [sliceIndexShrSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
          mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt,
          slice_evalHiCarrier_usize_adt]
      have h_ctx_pair :
          rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
          (hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared) ×
           hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))) := by
        rw [hsigIn]; rfl
      have h_comp1 :
          List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) =
          hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared) := by
        rw [hvalid.ctx.carrier_ref, hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt]
      have h_comp2 :
          Usize64 = hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) := by
        unfold PolyTyCtx.carrier; rw [hadt, slice_evalHiCarrier_usize_adt]
      let pair_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64 :=
        cast h_adt_pair (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      have hc_pair := mem_cast_prod_compat h_adt_pair
        ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair) h_comp1 h_comp2
        (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      have h_p1_eq :
          cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1 =
          cast (hvalid.ctx.carrier_slice (.typeVar 0))
            (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
              (cast (by rw [hsigIn]; rfl) binds.a_args :
                hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared) ×
                hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).1) := by
        have h1 := hc_pair.1
        have he1 : HEq (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1)
            (cast h_comp1 pair_l1.1) := (cast_heq _ _).trans (cast_heq _ _).symm
        have he2 : HEq (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).1
            (cast (hvalid.ctx.carrier_slice (.typeVar 0))
              (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
                (cast (by rw [hsigIn]; rfl) binds.a_args :
                  hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared) ×
                  hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).1)) := by
          have h_p_eq :
              (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).1 =
              (cast (by rw [hsigIn]; rfl) binds.a_args :
                hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared) ×
                hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).1 := by
            rw [cast_cast]
          rw [h_p_eq]; exact (cast_heq _ _).symm.trans (cast_heq _ _).symm
        exact eq_of_heq (he1.trans ((heq_of_eq h1).trans he2))
      have hrel_sl' : hvalid.bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized) hres_sl
          (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared) ×
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).1) a_hi_sl := by
        have h_rec_heq : ∀ {H₁ H₂ : HiTyRel T GF Eff pc} (h : H₁ = H₂) (a : H₁.HiTy),
            HEq (h ▸ a) a := fun h a => by subst h; rfl
        have h_eq : @Eq ((sliceHiTyRel H_T hsized).HiTy) (hH ▸ b.a_hi) a_hi_sl :=
          eq_of_heq ((h_rec_heq hH b.a_hi).trans (cast_heq _ _).symm)
        exact (congrArg (hvalid.bridge.rel _ _ hres_sl _) h_eq).mp hrel_sl
      have hrel_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T)
          (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1) a_hi_sl := by
        rw [h_p1_eq]
        exact (hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl _ _).mp hrel_sl'
      obtain ⟨hlen_l1, hrel_get⟩ := list_forall2_cast_left _ (mem_carrier_typeVar hvalid.ctx hnt).symm
        pair_l1.1 a_hi_sl hrel_f2
      let idx_us : UScalar ((Target.ptrSize T).bytesNat * 8) .Usize := idx_raw
      let idx64 : Usize64 := cast (congrArg (fun k => UScalar k .Usize) hvalid.bridge.hptr64) idx_us
      have hidx_val : idx64.val = pair_l1.2.val := by
        dsimp only [idx64]; rw [uscalar_cast_val hvalid.bridge.hptr64 idx_us]
        have hrel_v := (hvalid.bridge.rel_uint .Usize al_u hsz_u hal_u hres_u _ _).mp hrel_idx
        have h2 := hc_pair.2
        have hp2_eq :
            (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).2 =
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared) ×
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).2 := by
          rw [cast_cast]
        have h_c_eq : cast (hvalid.ctx.carrier_uint .Usize)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared) ×
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).2 = pair_l1.2 := by
          apply eq_of_heq
          exact (cast_heq _ _).trans ((heq_of_eq hp2_eq.symm).trans ((heq_of_eq h2.symm).trans (cast_heq _ _)))
        rw [← hrel_v, h_c_eq]
      have hidx_eq : idx64 = pair_l1.2 := usize64_eq_of_val_eq hidx_val
      rcases hargs_fn with ⟨a0, a1, hfloc_eq⟩
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      rcases arg_ptrs with _ | ⟨ap0, _ | ⟨ap1, _ | _⟩⟩ <;> simp at hlen_ap
      by_cases hix : idx64.toNat < a_hi_sl.length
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
            else hvalid.ctx.carrier info.sig.output) :=
          cast (by simp [hnoMut]) a_out0
        have hit_eq :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (sliceIndexShrPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
              pure res_val := by
          unfold sliceIndexShrPolyITreeModel slice_index_shr_itree
          dsimp only; rw [dite_eq_left hix_l1, cast_cast]
          have h_cast_it : ∀ {A B : Type}
              (hIT : _root_.ITree.ITree (termE ⊕ₑ Eff) A = _root_.ITree.ITree (termE ⊕ₑ Eff) B)
              (hAB : A = B) (x : A) (y : B),
              HEq x y → cast hIT (Pure.pure x) = Pure.pure y := by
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
        iapply threadWP_fupd
        imod Hwp with Hψ
        imodintro
        ihave Hix_wp := Hcore $$ %b.q %b.place %a_hi_sl %w_sl %us_b %idx64
          %(fun x_el => iprop(⌜x_el = a_hi_sl[idx64.toNat]'hix⌝ ∗ binds.Ψ res_val))
        have h_arg_eq_m :
            ((Value.Int (UScalar.val idx_raw) : MrValue),
              (uScalarHiTyRel (GF := GF) (Eff := Eff) pc UIntTy.Usize al_u hsz_u hal_u).semInterp.resolvedTy.ty) =
            ((Value.Int (UScalar.val idx64) : MrValue), Ty.Int (IntType.usizeTy T)) := by
          dsimp only [idx64, idx_us]; rw [uscalar_cast_val hvalid.bridge.hptr64 idx_raw, uScalarHiTyRel_resolvedTy]; rfl
        irevert Hargs; rw [h_arg_eq_m]; iintro Hargs
        iapply Hix_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([ap0, ap1])
          %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)),
             (.Int idx64.val, .Int (IntType.usizeTy T))])
          %callee_ret_ty [] [Hshr_b' Hpool_u Hψ Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · unfold sliceIndexShrLFnSpec
            isplitr; · ipureintro; exact ⟨rfl, haddr_b, hsp_b.1, hsp_b.2.1⟩
            isplitl [Hpool_u]; · iexact Hpool_u
            isplitl [Hshr_b']; · iexact Hshr_b'
            isplitr; · iexact Hinb_sz
            rw [slice_index_shr_itree_eq_pure a_hi_sl idx64 hix, wpWith_pure]
            imodintro; isplitr; · ipureintro; rfl
            iexact Hψ
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
          iunfold sliceIndexShrLFnSpec at Hpost
          icases Hpost with ⟨%hix', %hiw', %hiu', %hrv, Hpool_u', Hshr_el, #Hinb_el, Hwand, %hx_eq, Hψ⟩
          iapply threadWP_fupd
          let p_elem := sliceElemPlace b.place (sliceElemSz H_T hsized) idx64.toNat
          imod (loanAddrTok_alloc p_elem) with ⟨%ℓ_ret, #Haddr_ret⟩
          imodintro
          let b_ret : ShrPlaceBind T GF Eff pc :=
            { innerTy := .typeVar 0, H_in := H_T, place := p_elem, loan := ℓ_ret,
              q := b.q, a_hi := a_hi_sl[idx64.toNat]'hix,
              w := w_sl[idx64.toNat]'hiw', u := us_b[idx64.toNat]'hiu' }
          let retCur : CallBindCursor T GF Eff pc :=
            { shrBinds := fun r => if r == .free 0 then [b_ret] else [] }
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
                    (cast (hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Shared)
                      (cast (by rw [hsigOut]) a_out0))
                    (a_hi_sl[idx64.toNat]'hix) := by
                  have h_eq_car :
                      cast (hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Shared)
                        (cast (by rw [hsigOut]) a_out0) =
                      cast (mem_carrier_typeVar hvalid.ctx hnt).symm (pair_l1.1[pair_l1.2.toNat]'hix_l1) := by
                    apply eq_of_heq; dsimp only [a_out0]
                    exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
                  rw [h_eq_car]
                  have h_idx_get : a_hi_sl[idx64.toNat]'hix = a_hi_sl[pair_l1.2.toNat]'(hidx_eq ▸ hix) := by
                    simp only [hidx_eq]
                  rw [h_idx_get]
                  exact hrel_get pair_l1.2.toNat hix_l1 (hidx_eq ▸ hix)
                have hal_el : b_ret.place.aligned = true := by
                  dsimp only [b_ret, p_elem, sliceElemPlace, placeOffset]; exact hsp_b.2.1
                iapply (slice_ownCallRet_ref_inner_shr_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt info _ rv (.free 0) (.typeVar 0) b_ret H_T hb_tv hres_T hsigOut rfl rfl
                  ⟨hrv, hal_el, h_rel_el⟩)
                isplitr; · iexact Haddr_ret
                isplitl [Hshr_el]; · rw [← hx_eq]; iexact Hshr_el
                · rw [placeInboundsFor_sized_eq hsized]
                  isplitr
                  · ipureintro; exact sizedPlaceAddrBounds_sliceElemPlace H_T hsized haddr_b hsp_b.2.2.1 hix
                  · iexact Hinb_el
              · iapply (ShrReturnWands_of_noCompound binds retCur γt (by
                  intro ρ hρ; rw [hact, List.mem_singleton] at hρ; subst hρ; exact hcomp_eq))
                rw [hact]
                iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                iintro Hlist
                have hlist_ret : retCur.shrBinds (.free 0) = [b_ret] := by simp [retCur]
                rw [hlist_ret, hshr_eq]
                iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).mp $$ Hlist with ⟨_, Hshr_ret⟩
                isplitr; · iexact Haddr_b
                have hshr_back_conv :
                    (sliceHiTyRel H_T hsized).shrHiPlace γt b.q b.place a_hi_sl w_sl (.slice us_b) ⊢@{IProp GF}
                      b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
                  rw [hu_b]
                  exact slice_shrHiPlace_congr_H_slice_symm H_T hsized hH γt b.q b.place b.a_hi b.w (.slice us_b)
                iapply hshr_back_conv
                iapply Hwand
                dsimp only [b_ret]; rw [hx_eq]; iexact Hshr_ret
            · iexact Hpool'
      · have hix_l1 : ¬ (pair_l1.2.toNat < pair_l1.1.length) := by rw [← hidx_eq, hlen_l1]; exact hix
        have hit_ab :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (sliceIndexShrPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
              TermE.term .Abort := by
          unfold sliceIndexShrPolyITreeModel slice_index_shr_itree
          dsimp only; rw [dite_eq_right hix_l1, cast_cast]
          have h_cast_ab : ∀ {A B : Type}
              (hIT : _root_.ITree.ITree (termE ⊕ₑ Eff) A = _root_.ITree.ITree (termE ⊕ₑ Eff) B)
              (hAB : A = B), cast hIT (TermE.term .Abort) = TermE.term .Abort := by
            intro A B hIT hAB; subst hAB; rfl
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
          exact h_cast_ab _ h_ty_it
        irevert Hwp; dsimp only; rw [hit_ab, wpWith_term_eq]; iintro Hterm
        iapply threadWP_fupd
        imod Hterm with Hterm
        imodintro
        have Hwp_ab_lem : TermPost .Abort ⊢@{IProp GF}
            wpWith (MSpecs γt) ⊤ TermPost (slice_index_shr_itree (Eff := Eff) a_hi_sl idx64) (fun _ => iprop(⌜False⌝)) := by
          rw [slice_index_shr_itree_eq_abort a_hi_sl idx64 (Nat.le_of_not_lt hix), wpWith_term_eq]
          iintro Ht; imodintro; iexact Ht
        ihave Hwp_ab := Hwp_ab_lem $$ Hterm
        have h_arg_eq_m :
            ((Value.Int (UScalar.val idx_raw) : MrValue),
              (uScalarHiTyRel (GF := GF) (Eff := Eff) pc UIntTy.Usize al_u hsz_u hal_u).semInterp.resolvedTy.ty) =
            ((Value.Int (UScalar.val idx64) : MrValue), Ty.Int (IntType.usizeTy T)) := by
          dsimp only [idx64, idx_us]; rw [uscalar_cast_val hvalid.bridge.hptr64 idx_raw, uScalarHiTyRel_resolvedTy]; rfl
        irevert Hargs; rw [h_arg_eq_m]; iintro Hargs
        ihave Hix_wp := Hcore $$ %b.q %b.place %a_hi_sl %w_sl %us_b %idx64 %(fun _ => iprop(⌜False⌝))
        iapply Hix_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([ap0, ap1])
          %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)),
             (.Int idx64.val, .Int (IntType.usizeTy T))])
          %callee_ret_ty [] [Hshr_b' Hpool_u Hwp_ab Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · unfold sliceIndexShrLFnSpec
            isplitr; · ipureintro; exact ⟨rfl, haddr_b, hsp_b.1, hsp_b.2.1⟩
            isplitl [Hpool_u]; · iexact Hpool_u
            isplitl [Hshr_b']; · iexact Hshr_b'
            isplitr; · iexact Hinb_sz
            iexact Hwp_ab
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, _⟩ _
          irevert Hpost; dsimp only [sliceIndexShrLFnSpec]
          iintro ⟨%_, %_, %_, %_, _, _, _, _, Hfalse⟩
          iexfalso; iexact Hfalse

/-- Canonical `ExternFunCharon` builder for `<[T]>::index`. -/
noncomputable def mkSliceIndexShrExternFunCharon
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat) (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = sliceIndexShrSig) (hnt : 0 < fd.generics.numTypes)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (fnName : FnName) (mfn : MiniRust.Function)
          (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (q : Qp) (p_slice : MrPlace) (xs : List H_T.HiTy) (ws : List H_T.ShrWit)
          (us : List LLBCVal) (idx : Usize64) (Ψ : H_T.HiTy → IProp GF),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T⌝ -∗
          lfn_wp pc TermPost mfn (sliceIndexShrLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us idx Ψ))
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
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := sliceIndexShrPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_T, hsized, a0, a1, hres_T, hargs_fn⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (sliceIndexShr_aeneasPolyFnSpec_of_core hptr8 MSpecs TermPost hvalid info hinf hsig hnt hadt
      hres_T hsized (placeInboundsFor_slice_to_slicePlaceInboundsFor H_T hsized)
      binds mfn ⟨a0, a1, hargs_fn⟩ fnEnv.opaqueSpec)
    iintro %q %p_slice %xs %ws %us %idx %Ψ
    ihave Hc := hCore $$ [Hsglob Hspecs]
    · isplitr; · iexact Hsglob
      iexact Hspecs
    iapply Hc $$ %hvalid %hinst %fnName %mfn %H_T %hsized %q %p_slice %xs %ws %us %idx %Ψ []
    ipureintro; exact ⟨hkey, hfn, hres_T⟩

/-- Symbolic signature for `<[T]>::index_mut<'a>(&'a mut [T], usize) -> &'a mut T`. -/
def sliceIndexMutSig : SymFunSig where
  regions  := [.free 0]
  inputs   := [.ref (.free 0) (.slice (.typeVar 0)) .Mut, .scalar (.Integer (.Unsigned .Usize))]
  output   := .ref (.free 0) (.typeVar 0) .Mut
  outlives := []

theorem sliceIndexMutSig_hasNonStaticMut : sliceIndexMutSig.hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature sliceIndexMutSig
  simp only [SymFunSig.activeRegions, List.any_cons, List.any_nil, Bool.or_false]
  rw [SymTy.hasMutBorrowIn.eq_def]; simp

theorem sliceIndexMutSig_nestedInnerRegions : sliceIndexMutSig.nestedInnerRegions = [] := by
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [show sliceIndexMutSig.activeRegions = [.free 0] from rfl]
  simp only [List.filter_cons, List.filter_nil, sliceIndexMutSig, List.flatMap_cons, List.flatMap_nil]
  rw [SymTy.collectNestedOuterRegions.eq_def, SymTy.collectNestedOuterRegions.eq_def]
  simp only [List.append_nil]
  rw [SymTy.collectNestedOuterRegions.eq_def]
  simp [SymTy.collectNestedOuterRegions.eq_def]

theorem sliceIndexMut_outlivesDagOrder :
    (inferSigSlots sliceIndexMutSig).outlivesDagOrder = [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]
  rw [show sliceIndexMutSig.activeRegions = [.free 0] from rfl]
  rw [show outlivesChildrenFor sliceIndexMutSig = fun _ => [] from by
    funext r; unfold outlivesChildrenFor sliceIndexMutSig; rfl]
  rfl

theorem sliceIndexMut_mainInSlotTys :
    mainInSlotTysAt (inferSigSlots sliceIndexMutSig) (.free 0) = [.typeVar 0] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots sliceIndexMutSig).sig = sliceIndexMutSig from rfl]
  rw [show sliceIndexMutSig.nestedInnerRegions = [] from sliceIndexMutSig_nestedInnerRegions]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, sliceIndexMutSig]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp only [beq_self_eq_true, ↓reduceIte, SymTy.eraseSlotTy.eq_def]
  rw [SymTy.projMutSlotTysAt.eq_def]; simp

theorem sliceIndexMut_mainOutSlotTys :
    mainOutSlotTysAt (inferSigSlots sliceIndexMutSig) (.free 0) = [.slice (.typeVar 0)] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots sliceIndexMutSig).sig = sliceIndexMutSig from rfl]
  rw [show sliceIndexMutSig.nestedInnerRegions = [] from sliceIndexMutSig_nestedInnerRegions]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
    List.append_nil, sliceIndexMutSig, List.flatMap_cons]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp only [beq_self_eq_true, ↓reduceIte, SymTy.eraseSlotTy.eq_def]
  rw [SymTy.directMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]
  simp

/-- Layer-1 polymorphic `ITree` model for `<[T]>::index_mut(&mut [T], usize) -> &mut T`. -/
noncomputable def sliceIndexMutPolyITreeModel {krate : Crate} (fd : FunDecl)
    (adtMap : AdtCarrierMap) (aliasFuel : Nat)
    (hnt : 0 < fd.generics.numTypes)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = sliceIndexMutSig) (hinfo_eq : info = inferSigSlots info.sig) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals _ dicts a_args =>
    let pair : List (tyCarriers ⟨0, hnt⟩) × Usize64 :=
      cast (by
        dsimp only [ParamTuple]
        rw [hinf]; dsimp only
        rw [hsig]; dsimp only [sliceIndexMutSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
          mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt,
          slice_evalHiCarrier_usize_adt]) a_args
    cast (by
      simp only [ReturnAndBackTuple, hinf]
      rw [hinfo_eq, hsig]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if sliceIndexMutSig.hasNonStaticMutSignature then
            evalHiCarrier krate fd tyCarriers constVals dicts sliceIndexMutSig.output adtMap ×
            BackClosureTuple Eff krate fd tyCarriers constVals dicts (inferSigSlots sliceIndexMutSig) adtMap
          else evalHiCarrier krate fd tyCarriers constVals dicts sliceIndexMutSig.output adtMap)
      rw [sliceIndexMutSig_hasNonStaticMut]
      dsimp only [↓reduceIte, BackClosureTuple]
      rw [sliceIndexMut_outlivesDagOrder]
      dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots sliceIndexMutSig).sig.nestedInnerRegions = [] from sliceIndexMutSig_nestedInnerRegions]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [sliceIndexMut_mainInSlotTys, sliceIndexMut_mainOutSlotTys]
      simp [sliceIndexMutSig, rightProdType,
        mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
        mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt])
      (slice_index_mut_itree (Eff := Eff) pair.1 pair.2)

/-- Lift `sliceIndexMutLFnSpec` cleanly into `OwnStateSpecs.aeneasPolyFnSpec`
    (covering both in-bounds element `&mut T` focus + backward slice update and out-of-bounds `Abort`). -/
theorem sliceIndexMut_aeneasPolyFnSpec_of_core
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = sliceIndexMutSig) (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hSliceInb : ∀ p, PlaceInboundsFor (sliceHiTyRel H_T hsized) p ⊢@{IProp GF}
      SlicePlaceInboundsFor (sliceElemSz H_T hsized) p)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function) (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_slice : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal) (idx : Usize64)
        (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF),
      lfn_wp pc TermPost func (sliceIndexMutLFnSpec MSpecs TermPost H_T hsized p_slice xs vs idx Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (sliceIndexMutPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig hinfo_eq)
          binds hadt opaqueSpec) := by
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by
    rw [hsig]; exact sliceIndexMutSig_hasNonStaticMut
  have hact : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by
    rw [hinfo_eq, hsig]; exact sliceIndexMut_outlivesDagOrder
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]; change sliceIndexMutSig.nestedInnerRegions.contains (.free 0) = false
    rw [sliceIndexMutSig_nestedInnerRegions]; rfl
  have hsigIn : info.sig.inputs = [.ref (.free 0) (.slice (.typeVar 0)) .Mut, .scalar (.Integer (.Unsigned .Usize))] := by
    rw [hsig]; rfl
  have hsigOut : info.sig.output = .ref (.free 0) (.typeVar 0) .Mut := by rw [hsig]; rfl
  have hres_sl : hvalid.env.resolve? (.slice (.typeVar 0)) = some (sliceHiTyRel H_T hsized) :=
    resolveSymHiTyRel?_slice_typeVar0 hvalid.env hres_T hsized
  have hb_sl : (SymTy.slice (.typeVar 0)).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTy.hasBorrows.eq_def]
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  have htwf := pc.polyTysWf.target_wf
  unfold LLBC.Poly.TargetBasicWf at htwf
  simp only [Bool.and_eq_true, beq_iff_eq] at htwf
  have hsz_u : Target.validSize T (UIntTy.toMiniIntType T .Usize).size = true := by
    change Target.validSize T (IntType.usizeTy T).size = true; exact htwf.1.1.2
  have hpow_u : SpecInt.isPowerOfTwo (Target.ptrSize T).bytes = true := by rw [hptr8]; decide
  let al_u : Align := min ⟨(Target.ptrSize T).bytes.toNat.log2⟩ (Target.intMaxAlign T)
  have hal_u : (UIntTy.toMiniIntType T .Usize).align? T = some al_u := by
    change (IntType.usizeTy T).align? T = some al_u
    simp [IntType.usizeTy, IntType.align?, Align.fromBytes, hpow_u, al_u]
  have hres_u : hvalid.env.resolve? (.scalar (.Integer (.Unsigned .Usize))) =
      some (uScalarHiTyRel pc .Usize al_u hsz_u hal_u) := by
    dsimp only [HiTypeEnv.resolve?]
    rw [resolveSymHiTyRel?_uint]; unfold resolveUScalarHiTyRel?; dsimp only; simp only [hsz_u, ↓reduceDIte]
    split
    · next al' hal' => rw [hal_u] at hal'; cases hal'; rfl
    · next hnone => rw [hal_u] at hnone; cases hnone
  have hb_u : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre
  iunfold aeneasSigFnSpec at Hpre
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
        ⟨%idx_raw, %⟨hty1, hrel_idx⟩, Hown_idx⟩
      subst hty1
      icases (uScalarHiTyRel_usize_hiOwnVal_iff al_u hsz_u hal_u γt idx_raw mv1).mp $$ Hown_idx with ⟨%hmv1, _⟩
      subst hmv1
      let a_hi_list : List H_T.HiTy := a_hi_sl
      have hinb_b_conv :
          PlaceInboundsFor (sliceHiTyRel H_T hsized) b.place ⊢@{IProp GF}
            SlicePlaceInboundsFor (sliceElemSz H_T hsized) b.place :=
        hSliceInb b.place
      icases hinb_b_conv $$ Hinb_b with #Hinb_sl
      icases (sliceOwnHiPlace_val_eq_slice H_T hsized γt b.place a_hi_list v_b) $$ Hown_b with
        ⟨%vs_b, %hv_b, Hown_b'⟩
      icases slice_ownHiPlace_pure_meta H_T hsized γt b.place a_hi_list vs_b $$ Hown_b' with
        ⟨%⟨hvlen, hsp_b⟩, Hown_b'⟩
      icases slicePlaceInboundsFor_elim (sliceElemSz H_T hsized) b.place a_hi_list.length (hvlen ▸ hsp_b.1) $$ Hinb_sl with
        ⟨#Hinb_sz, %haddr_b⟩
      have h_adt_pair :
          ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64) := by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [sliceIndexMutSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
          mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt,
          slice_evalHiCarrier_usize_adt]
      have h_ctx_pair :
          rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
          (hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut) ×
           hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))) := by
        rw [hsigIn]; rfl
      have h_comp1 :
          List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) =
          hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut) := by
        rw [hvalid.ctx.carrier_ref, hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt]
      have h_comp2 :
          Usize64 = hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) := by
        unfold PolyTyCtx.carrier; rw [hadt, slice_evalHiCarrier_usize_adt]
      let pair_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) × Usize64 :=
        cast h_adt_pair (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      have hc_pair := mem_cast_prod_compat h_adt_pair
        ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair) h_comp1 h_comp2
        (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      have h_p1_eq :
          cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1 =
          cast (hvalid.ctx.carrier_slice (.typeVar 0))
            (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Mut)
              (cast (by rw [hsigIn]; rfl) binds.a_args :
                hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut) ×
                hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).1) := by
        have h1 := hc_pair.1
        have he1 : HEq (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1)
            (cast h_comp1 pair_l1.1) := (cast_heq _ _).trans (cast_heq _ _).symm
        have he2 : HEq (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).1
            (cast (hvalid.ctx.carrier_slice (.typeVar 0))
              (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Mut)
                (cast (by rw [hsigIn]; rfl) binds.a_args :
                  hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut) ×
                  hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).1)) := by
          have h_p_eq :
              (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).1 =
              (cast (by rw [hsigIn]; rfl) binds.a_args :
                hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut) ×
                hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).1 := by
            rw [cast_cast]
          rw [h_p_eq]; exact (cast_heq _ _).symm.trans (cast_heq _ _).symm
        exact eq_of_heq (he1.trans ((heq_of_eq h1).trans he2))
      have hrel_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T)
          (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1) a_hi_list := by
        rw [h_p1_eq]
        exact (hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl _ a_hi_sl).mp hrel_sl
      obtain ⟨hlen_l1, hrel_get⟩ := list_forall2_cast_left _ (mem_carrier_typeVar hvalid.ctx hnt).symm
        pair_l1.1 a_hi_list hrel_f2
      let idx_us : UScalar ((Target.ptrSize T).bytesNat * 8) .Usize := idx_raw
      let idx64 : Usize64 := cast (congrArg (fun k => UScalar k .Usize) hvalid.bridge.hptr64) idx_us
      have hidx_val : idx64.val = pair_l1.2.val := by
        dsimp only [idx64]; rw [uscalar_cast_val hvalid.bridge.hptr64 idx_us]
        have hrel_v := (hvalid.bridge.rel_uint .Usize al_u hsz_u hal_u hres_u _ _).mp hrel_idx
        have h2 := hc_pair.2
        have hp2_eq :
            (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).2 =
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut) ×
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).2 := by
          rw [cast_cast]
        have h_c_eq : cast (hvalid.ctx.carrier_uint .Usize)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut) ×
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))).2 = pair_l1.2 := by
          apply eq_of_heq
          exact (cast_heq _ _).trans ((heq_of_eq hp2_eq.symm).trans ((heq_of_eq h2.symm).trans (cast_heq _ _)))
        rw [← hrel_v, h_c_eq]
      have hidx_eq : idx64 = pair_l1.2 := usize64_eq_of_val_eq hidx_val
      rcases hargs_fn with ⟨a0, a1, hfloc_eq⟩
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      rcases arg_ptrs with _ | ⟨ap0, _ | ⟨ap1, _ | _⟩⟩ <;> simp at hlen_ap
      have h_bk_eq :
          (hvalid.ctx.tyCarriers ⟨0, hnt⟩ → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))) =
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by
        rw [hinfo_eq, show info.sig = sliceIndexMutSig from hsig]
        dsimp only [BackClosureTuple]
        rw [sliceIndexMut_outlivesDagOrder]
        dsimp only [List.map, rightProdType, BackRegionClosure]
        rw [show (inferSigSlots sliceIndexMutSig).sig.nestedInnerRegions = [] from sliceIndexMutSig_nestedInnerRegions]
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
        rw [sliceIndexMut_mainInSlotTys, sliceIndexMut_mainOutSlotTys, hadt]
        simp [rightProdType, slice_evalHiCarrier_slice_adt, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt]
      have h_out_eq : hvalid.ctx.tyCarriers ⟨0, hnt⟩ = hvalid.ctx.carrier info.sig.output := by
        rw [hsigOut, hvalid.ctx.carrier_ref]; exact (mem_carrier_typeVar hvalid.ctx hnt).symm
      by_cases hix : idx64.toNat < a_hi_list.length
      · have hix_l1 : pair_l1.2.toNat < pair_l1.1.length := by rw [← hidx_eq, hlen_l1]; exact hix
        let a_out0 : hvalid.ctx.carrier info.sig.output :=
          cast h_out_eq (pair_l1.1[pair_l1.2.toNat]'hix_l1)
        let bk_fn : hvalid.ctx.tyCarriers ⟨0, hnt⟩ → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) :=
          fun el' => pure (pair_l1.1.set pair_l1.2.toNat el')
        let bk_raw : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap :=
          cast h_bk_eq bk_fn
        let res_val :
            (if info.sig.hasNonStaticMutSignature then
              hvalid.ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
            else hvalid.ctx.carrier info.sig.output) :=
          cast (by simp [hmut_true]) (a_out0, bk_raw)
        have hit_eq :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (sliceIndexMutPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig hinfo_eq
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
              pure res_val := by
          unfold sliceIndexMutPolyITreeModel slice_index_mut_itree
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
        iapply threadWP_fupd
        imod Hwp with Hψ
        imodintro
        ihave Hix_wp := Hcore $$ %b.place %a_hi_list %vs_b %idx64
          %(fun p => iprop(⌜p.1 = a_hi_list[idx64.toNat]'hix⌝ ∗ binds.Ψ res_val))
        have h_arg_eq_m :
            ((Value.Int (UScalar.val idx_raw) : MrValue),
              (uScalarHiTyRel (GF := GF) (Eff := Eff) pc UIntTy.Usize al_u hsz_u hal_u).semInterp.resolvedTy.ty) =
            ((Value.Int (UScalar.val idx64) : MrValue), Ty.Int (IntType.usizeTy T)) := by
          dsimp only [idx64, idx_us]; rw [uscalar_cast_val hvalid.bridge.hptr64 idx_raw, uScalarHiTyRel_resolvedTy]; rfl
        irevert Hargs; rw [h_arg_eq_m]; iintro Hargs
        iapply Hix_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([ap0, ap1])
          %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)),
             (.Int idx64.val, .Int (IntType.usizeTy T))])
          %callee_ret_ty [] [Hown_b' Hpool_u Hψ Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · unfold sliceIndexMutLFnSpec
            isplitr; · ipureintro; exact ⟨rfl, haddr_b, hvlen ▸ hsp_b.1, hsp_b.2.1⟩
            isplitl [Hpool_u]; · iexact Hpool_u
            isplitl [Hown_b']; · iexact Hown_b'
            isplitr; · iexact Hinb_sz
            rw [slice_index_mut_itree_eq_pure a_hi_list idx64 hix, wpWith_pure]
            imodintro; isplitr; · ipureintro; rfl
            iexact Hψ
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
          iunfold sliceIndexMutLFnSpec at Hpost
          icases Hpost with ⟨%hix', %v_i, %hrv, Hpool_u', Hown_el, #Hinb_el, Hwand, %hx_eq, Hψ⟩
          iapply threadWP_fupd
          let p_elem := sliceElemPlace b.place (sliceElemSz H_T hsized) idx64.toNat
          imod (loanAddrTok_alloc p_elem) with ⟨%ℓ_ret, #Haddr_ret⟩
          imodintro
          let b_ret : MutPlaceBind T GF Eff pc :=
            { innerTy := .typeVar 0, H_in := H_T, place := p_elem, loan := ℓ_ret }
          let retCur : CallBindCursor T GF Eff pc :=
            { mutBinds := fun r => if r == .free 0 then [b_ret] else [] }
          iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hown_el Hwand Hpool'] Hpts
          · ipureintro; exact hjmp
          · isplitr [Hpool']
            · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
              iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
              isplitl [Hψ]; · iexact Hψ
              isplitl [Hpool_u']; · iexact Hpool_u'
              dsimp only [res_val]
              rw [ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
              isplitl [Hown_el]
              · have h_rel_el : hvalid.bridge.rel (.typeVar 0) H_T hres_T
                    (cast (by rw [hsigOut]; exact hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Mut) a_out0)
                    (a_hi_list[idx64.toNat]'hix) := by
                  have h_eq_car :
                      cast (by rw [hsigOut]; exact hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Mut) a_out0 =
                      cast (mem_carrier_typeVar hvalid.ctx hnt).symm (pair_l1.1[pair_l1.2.toNat]'hix_l1) := by
                    apply eq_of_heq; dsimp only [a_out0]
                    exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                  rw [h_eq_car]
                  have h_idx_get : a_hi_list[idx64.toNat]'hix = a_hi_list[pair_l1.2.toNat]'(hidx_eq ▸ hix) := by
                    simp only [hidx_eq]
                  rw [h_idx_get]
                  exact hrel_get pair_l1.2.toNat hix_l1 (hidx_eq ▸ hix)
                have hal_el : b_ret.place.aligned = true := by
                  dsimp only [b_ret, p_elem, sliceElemPlace, placeOffset]; exact hsp_b.2.1
                iapply (slice_ownCallRet_ref_inner_mut_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt info a_out0 rv b_ret (.typeVar 0) H_T hb_tv hres_T hsigOut rfl rfl
                  v_i (a_hi_list[idx64.toNat]'hix) ⟨hrv, hal_el, h_rel_el⟩)
                isplitr; · iexact Haddr_ret
                isplitl [Hown_el]; · rw [← hx_eq]; iexact Hown_el
                · rw [placeInboundsFor_sized_eq hsized]
                  isplitr
                  · ipureintro; exact sizedPlaceAddrBounds_sliceElemPlace H_T hsized haddr_b hsp_b.2.2.1 hix
                  · iexact Hinb_el
              isplitl [Hwand]
              · unfold BackTupleSpec
                rw [backTupleSpecAux_single _ _ _ _ _ _ _ _ _ _ _ hdag_eq hno_ni]
                unfold MainBackClosureSpec
                iintro %_TermPost' %a_in' %Ψ_back Hpool_b Hwire Hwp_back
                have hmi : mainInSlotTysAt info (.free 0) = [.typeVar 0] := by
                  rw [hinfo_eq, hsig]; exact sliceIndexMut_mainInSlotTys
                have hmo : mainOutSlotTysAt info (.free 0) = [.slice (.typeVar 0)] := by
                  rw [hinfo_eq, hsig]; exact sliceIndexMut_mainOutSlotTys
                have h_ret_mut : retCur.mutBinds (.free 0) = [b_ret] := by simp [retCur]
                have h_in_dir1 : (info.sig.output.directMutSlotTysAt (.free 0)).length = 1 := by
                  rw [hsigOut]; simp [SymTy.directMutSlotTysAt.eq_def]
                have h_in_proj0 : (info.sig.output.projMutSlotTysAt (.free 0)).length = 0 := by
                  rw [hsigOut]; simp [SymTy.projMutSlotTysAt.eq_def]
                have h_in_nest0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.output.nestedMutInnerSlotsAt (.free 0) else []).length = 0 := by
                  rw [hno_ni]; rfl
                let a_in_tv : hvalid.ctx.carrier (.typeVar 0) :=
                  cast (by rw [hmi]; rfl) a_in'
                have h_unpack_in :
                    unpackRightProd hvalid.ctx (mainInSlotTysAt info (.free 0)) a_in' =
                    [⟨.typeVar 0, a_in_tv⟩] := by
                  rw [mem_unpackRightProd_singleton hvalid.ctx hmi a_in']
                irevert Hwire
                rw [h_ret_mut, h_unpack_in]
                iintro Hwire
                icases (ownMainSlotTuple_direct_singleton_mp hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt (.free 0) _ _ _ h_in_dir1 h_in_proj0 h_in_nest0 b_ret (.typeVar 0) a_in_tv) $$
                  Hwire with Hmut_ret
                icases (ownMutBindPlace_elim_typeVar hvalid.env hvalid.ctx hvalid.bridge γt b_ret 0
                  hsized hres_T rfl a_in_tv) $$ Hmut_ret with ⟨%v_in', %a'_hi, %⟨_, hrel_a'⟩, _, Hown_ret, _⟩
                icases Hwand $$ %a'_hi %v_in' Hown_ret with ⟨%vs', Hsl_upd⟩
                let a'_l1 : hvalid.ctx.tyCarriers ⟨0, hnt⟩ :=
                  cast (mem_carrier_typeVar hvalid.ctx hnt) a_in_tv
                let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) :=
                  cast (by rw [hmo]; simp [rightProdType, hvalid.ctx.carrier_slice,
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
                  (B_in := hvalid.ctx.tyCarriers ⟨0, hnt⟩)
                  (B_out := List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
                  (F_back := BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                    hvalid.ctx.dicts info hvalid.ctx.adtMap)
                  h_bk_eq h_f2_ty
                  (by rw [hmi]; simp [rightProdType, mem_carrier_typeVar hvalid.ctx hnt])
                  (by rw [hmo]; simp [rightProdType, hvalid.ctx.carrier_slice,
                    mem_carrier_typeVar hvalid.ctx hnt])
                  bk_fn a_in'
                have h_arg_cast : cast (by rw [hmi]; simp [rightProdType, mem_carrier_typeVar hvalid.ctx hnt] :
                    (hvalid.ctx.tyCarriers ⟨0, hnt⟩ = rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier))).symm a_in' =
                    a'_l1 := by
                  apply eq_of_heq; dsimp only [a'_l1, a_in_tv]
                  exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
                have hcl_eq' : (cast h_f2_ty bk_raw) a_in' = pure a_out := by
                  dsimp only [bk_raw]
                  rw [hcl_eq, h_arg_cast]
                  dsimp only [bk_fn]
                  have h_p_c : ∀ {A B : Type} (h : A = B) (x : A) (y : B),
                      HEq x y →
                      cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h) (Pure.pure x) = Pure.pure y := by
                    intro A B h x y he; subst h; cases he; rfl
                  refine h_p_c (by rw [hmo]; simp [rightProdType, hvalid.ctx.carrier_slice,
                    mem_carrier_typeVar hvalid.ctx hnt]) _ a_out ?_
                  dsimp only [a_out]
                  exact (cast_heq _ _).symm
                irevert Hwp_back; rw [hcl_eq', wpWith_pure]; iintro Hwp_back
                imod Hwp_back with Hψ_back
                imodintro
                iexists a_out
                isplitl [Hpool_b]; · iexact Hpool_b
                isplitr [Hψ_back]
                · rw [hmut_eq, hproj_eq, hnest_eq, hnest_proj_eq]
                  let a_out_sl : hvalid.ctx.carrier (.slice (.typeVar 0)) :=
                    cast (by rw [hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt])
                      (pair_l1.1.set pair_l1.2.toNat a'_l1)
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
                      a_out_sl (a_hi_list.set idx64.toNat a'_hi) := by
                    rw [hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl]
                    have h_set_eq :
                        cast (hvalid.ctx.carrier_slice (.typeVar 0)) a_out_sl =
                        (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.1).set
                          idx64.toNat (cast (mem_carrier_typeVar hvalid.ctx hnt).symm a'_l1) := by
                      have h_cast_list :
                          cast (hvalid.ctx.carrier_slice (.typeVar 0)) a_out_sl =
                          cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm)
                            (pair_l1.1.set pair_l1.2.toNat a'_l1) := by
                        apply eq_of_heq; dsimp only [a_out_sl]
                        exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                      rw [h_cast_list, hidx_eq]
                      have h_map_set : ∀ {A B : Type} (h : A = B) (l : List A) (i : Nat) (x : A),
                          cast (congrArg List h) (l.set i x) = (cast (congrArg List h) l).set i (cast h x) := by
                        intro A B h l i x; subst h; rfl
                      exact h_map_set (mem_carrier_typeVar hvalid.ctx hnt).symm pair_l1.1 pair_l1.2.toNat a'_l1
                    rw [h_set_eq]
                    have h_a'_eq : cast (mem_carrier_typeVar hvalid.ctx hnt).symm a'_l1 = a_in_tv := by
                      apply eq_of_heq; dsimp only [a'_l1]; exact (cast_heq _ _).trans (cast_heq _ _)
                    rw [h_a'_eq]
                    exact forall2_rel_set hrel_f2 idx64.toNat hrel_a'
                  iapply (ownMutBindPlace_restore_slice_typeVar0 hvalid.bridge γt b hsized hres_T
                    hb_nb her_b a_out_sl (a_hi_list.set idx64.toNat a'_hi)
                    (.slice vs') hal_b hrel_upd)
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
      · have hix_l1 : ¬ (pair_l1.2.toNat < pair_l1.1.length) := by rw [← hidx_eq, hlen_l1]; exact hix
        have hit_ab :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (sliceIndexMutPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig hinfo_eq
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
              TermE.term .Abort := by
          unfold sliceIndexMutPolyITreeModel slice_index_mut_itree
          dsimp only; rw [dite_eq_right hix_l1, cast_cast]
          have h_cast_ab : ∀ {A B : Type}
              (hIT : _root_.ITree.ITree (termE ⊕ₑ Eff) A = _root_.ITree.ITree (termE ⊕ₑ Eff) B)
              (hAB : A = B), cast hIT (TermE.term .Abort) = TermE.term .Abort := by
            intro A B hIT hAB; subst hAB; rfl
          have h_ty_it :
              (hvalid.ctx.tyCarriers ⟨0, hnt⟩ ×
                (hvalid.ctx.tyCarriers ⟨0, hnt⟩ → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) =
              (if info.sig.hasNonStaticMutSignature then
                hvalid.ctx.carrier info.sig.output ×
                BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
              else hvalid.ctx.carrier info.sig.output) := by
            rw [hmut_true]
            simp only [↓reduceIte]
            rw [h_bk_eq, ← h_out_eq]
          exact h_cast_ab _ h_ty_it
        irevert Hwp; dsimp only; rw [hit_ab, wpWith_term_eq]; iintro Hterm
        iapply threadWP_fupd
        imod Hterm with Hterm
        imodintro
        have Hwp_ab_lem : TermPost .Abort ⊢@{IProp GF}
            wpWith (MSpecs γt) ⊤ TermPost (slice_index_mut_itree (Eff := Eff) a_hi_list idx64)
              (fun _ => iprop(⌜False⌝)) := by
          rw [slice_index_mut_itree_eq_abort a_hi_list idx64 (Nat.le_of_not_lt hix), wpWith_term_eq]
          iintro Ht; imodintro; iexact Ht
        ihave Hwp_ab := Hwp_ab_lem $$ Hterm
        have h_arg_eq_m :
            ((Value.Int (UScalar.val idx_raw) : MrValue),
              (uScalarHiTyRel (GF := GF) (Eff := Eff) pc UIntTy.Usize al_u hsz_u hal_u).semInterp.resolvedTy.ty) =
            ((Value.Int (UScalar.val idx64) : MrValue), Ty.Int (IntType.usizeTy T)) := by
          dsimp only [idx64, idx_us]; rw [uscalar_cast_val hvalid.bridge.hptr64 idx_raw, uScalarHiTyRel_resolvedTy]; rfl
        irevert Hargs; rw [h_arg_eq_m]; iintro Hargs
        ihave Hix_wp := Hcore $$ %b.place %a_hi_list %vs_b %idx64 %(fun _ => iprop(⌜False⌝))
        iapply Hix_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([ap0, ap1])
          %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)),
             (.Int idx64.val, .Int (IntType.usizeTy T))])
          %callee_ret_ty [] [Hown_b' Hpool_u Hwp_ab Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · unfold sliceIndexMutLFnSpec
            isplitr; · ipureintro; exact ⟨rfl, haddr_b, hvlen ▸ hsp_b.1, hsp_b.2.1⟩
            isplitl [Hpool_u]; · iexact Hpool_u
            isplitl [Hown_b']; · iexact Hown_b'
            isplitr; · iexact Hinb_sz
            iexact Hwp_ab
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, _⟩ _
          irevert Hpost; dsimp only [sliceIndexMutLFnSpec]
          iintro ⟨%_, %_, %_, _, _, _, _, %hf⟩
          exact False.elim hf

/-- Canonical `ExternFunCharon` builder for `<[T]>::index_mut`. -/
noncomputable def mkSliceIndexMutExternFunCharon
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat) (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = sliceIndexMutSig) (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (fnName : FnName) (mfn : MiniRust.Function)
          (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (p_slice : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal) (idx : Usize64)
          (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T⌝ -∗
          lfn_wp pc TermPost mfn (sliceIndexMutLFnSpec MSpecs TermPost H_T hsized p_slice xs vs idx Ψ))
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
  funId     := funId
  fd        := fd
  hfind     := hfind
  adtMap    := adtMap
  aliasFuel := aliasFuel
  l1Env     := l1Env
  info      := info
  hinf      := hinf
  pureShrOk := true
  fModel    := sliceIndexMutPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig hinfo_eq
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_T, hsized, a0, a1, hres_T, hargs_fn⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (sliceIndexMut_aeneasPolyFnSpec_of_core hptr8 MSpecs TermPost hvalid info hinf hsig hinfo_eq
      hnt hadt hres_T hsized (placeInboundsFor_slice_to_slicePlaceInboundsFor H_T hsized)
      binds mfn ⟨a0, a1, hargs_fn⟩ fnEnv.opaqueSpec)
    iintro %p_slice %xs %vs %idx %Ψ
    ihave Hc := hCore $$ [Hsglob Hspecs]
    · isplitr; · iexact Hsglob
      iexact Hspecs
    iapply Hc $$ %hvalid %hinst %fnName %mfn %H_T %hsized %p_slice %xs %vs %idx %Ψ []
    ipureintro; exact ⟨hkey, hfn, hres_T⟩

end SliceIndexSection

end Aeneas.Stdlib
