/-
  Mode-2 Borrow-Generalized `core::mem::swap<&'2 mut U>` (`Aeneas.Stdlib.MemSwapMutRefMode2WP`),
  companion to `MemSwapMode2WP` (`2B.2`):
  - Proves `OwnStateSpecs.aeneasMode2FnSpec` (`memSwapMutRefMode2FnSpec`) directly via
    slot-index-aware `OwnStateSpecs.DagWirePreds` (`[B3a]`) and linear `nestedInTicket`
    conservation (`[P1-4]`), with zero `hb_ok` bind premises (`[P1-2]`).
  - `memSwapMutRefITree`, `memSwap_mutRef_mode2FnSpec_of_core`,
    `mkMemSwapMutRefMode2Entry`, and `mkMemSwapMutRefMode2Entry_sound`.
-/
import Proofs.Aeneas.Stdlib.MemSwapMode2WP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Sym

private theorem list_attach_map_eq {α β : Type} (l : List α) (f : α → β) :
    (l.attach.map fun x => f x.1) = l.map f := by
  induction l <;> simp_all

mutual
  private theorem mut_eraseSlotRegions_idem : ∀ tr : SymTraitRef, tr.eraseSlotRegions.eraseSlotRegions = tr.eraseSlotRegions
    | .clause _ | .selfId => by simp [SymTraitRef.eraseSlotRegions]
    | .parentClause b _ | .itemClause b _ _ => by simp [SymTraitRef.eraseSlotRegions, mut_eraseSlotRegions_idem b]
    | .traitImpl tid rs ts cs trs => by
      simp only [SymTraitRef.eraseSlotRegions]
      rw [list_attach_map_eq ts SymTy.eraseSlotTy, list_attach_map_eq trs SymTraitRef.eraseSlotRegions,
          list_attach_map_eq, list_attach_map_eq, List.map_map, List.map_map, List.map_map]
      congr 1
      · exact List.map_congr_left fun t ht =>
          have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt tid rs ts cs trs t ht; SymTy.eraseSlotTy_idem t
      · exact List.map_congr_left fun r hr =>
          have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt tid rs ts cs trs r hr; mut_eraseSlotRegions_idem r
    | .builtinOrAuto tid assocTys => by
      simp only [SymTraitRef.eraseSlotRegions]
      rw [list_attach_map_eq assocTys (fun p => (p.1, p.2.eraseSlotTy)),
          list_attach_map_eq (assocTys.map (fun p => (p.1, p.2.eraseSlotTy))) (fun p => (p.1, p.2.eraseSlotTy)),
          List.map_map]
      congr 1
      exact List.map_congr_left fun ⟨a, t⟩ ht =>
        have h1 := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
        have : sizeOf t < 1 + tid + sizeOf assocTys := by simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h1; exact h1
        Prod.ext rfl (SymTy.eraseSlotTy_idem t)
  termination_by tr => sizeOf tr

  theorem SymTy.eraseSlotTy_idem : ∀ t : SymTy, t.eraseSlotTy.eraseSlotTy = t.eraseSlotTy
    | .scalar _ | .typeVar _ | .fnDef _ _ | .never => by simp [SymTy.eraseSlotTy]
    | .tuple elems => by
      simp only [SymTy.eraseSlotTy]
      rw [list_attach_map_eq elems SymTy.eraseSlotTy, list_attach_map_eq, List.map_map]
      congr 1
      exact List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; SymTy.eraseSlotTy_idem e
    | .array e _ | .slice e | .box e | .pattern e _ | .rawPtr e _ => by
      rw [SymTy.eraseSlotTy.eq_def, SymTy.eraseSlotTy.eq_def]; simp [SymTy.eraseSlotTy_idem e]
    | .ref _ e _ => by
      have h1 : ∀ r' e' k', (SymTy.ref r' e' k').eraseSlotTy = e'.eraseSlotTy := fun _ _ _ => by
        rw [SymTy.eraseSlotTy.eq_def]
      rw [h1]; exact SymTy.eraseSlotTy_idem e
    | .fnPtr inputs output => by
      simp only [SymTy.eraseSlotTy]
      rw [list_attach_map_eq inputs SymTy.eraseSlotTy, list_attach_map_eq, List.map_map]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he =>
        have := @SymTy.mem_fnPtr_inputs_sizeOf_lt inputs output e he; SymTy.eraseSlotTy_idem e))
        (SymTy.eraseSlotTy_idem output)
    | .adt tid rs ts cs trs => by
      simp only [SymTy.eraseSlotTy]
      rw [list_attach_map_eq ts SymTy.eraseSlotTy, list_attach_map_eq trs SymTraitRef.eraseSlotRegions,
          list_attach_map_eq, list_attach_map_eq, List.map_map, List.map_map, List.map_map]
      congr 1
      · exact List.map_congr_left fun e he =>
          have := @SymTy.mem_adt_types_sizeOf_lt tid rs ts cs trs e he; SymTy.eraseSlotTy_idem e
      · exact List.map_congr_left fun r hr =>
          have := @SymTy.mem_adt_traitRefs_sizeOf_lt tid rs ts cs trs r hr; mut_eraseSlotRegions_idem r
    | .traitType tr _ => by simp [SymTy.eraseSlotTy, mut_eraseSlotRegions_idem tr]
  termination_by t => sizeOf t
end

end Aeneas.Sym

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

section MemSwapMutRefMode2

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Post-`[B3a]` alias: `OwnStateSpecs.DagWirePreds` carries `(ρ, k)` slot indices and
    `nestedInTicket` directly, so `memSwapMutRefMode2FnSpec` is `OwnStateSpecs.aeneasMode2FnSpec`. -/
noncomputable abbrev memSwapMutRefMode2FnSpec
    {krate : Crate} {fd_inst : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap aliasFuel l1Env)
    (sig_poly : SymFunSig) (gs : Gen.GenSubst) (numTraitClauses : Nat := 0)
    (callerOutlives : List (RegionVar × RegionVar) := [])
    (f_mode2 :
      let info := mode2SigInfo sig_poly gs numTraitClauses callerOutlives
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          hvalid.ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
        else hvalid.ctx.carrier info.sig.output))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
      (mode2SigInfo sig_poly gs numTraitClauses callerOutlives))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) : LFnSpec GF :=
  aeneasMode2FnSpec MSpecs TermPost hvalid sig_poly gs numTraitClauses callerOutlives f_mode2 binds opaqueSpec

/-! ### 1. Disjointness & `elemOwnHiPlace_ptr_inbounds_acc` -/

private theorem not_valid_own_one_op {dq : DFrac} (hv : ✓ (DFrac.own 1 • dq)) : False := by
  have hlt : (1 : Qp).val < 1 := DFrac.valid_own_op hv
  exact (by decide : ¬ ((1 : Rat) < 1)) hlt

private theorem ptrSize_bytesNat_pos_of_inBounds {x : Int} {sg : Signedness}
    (h : SpecInt.inBounds x sg (Target.ptrSize T) = true) :
    0 < (Target.ptrSize T).bytesNat := by
  unfold SpecInt.inBounds at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  have hnz : (Target.ptrSize T).isZero = false := h.1
  unfold Size.isZero at hnz
  change 0 < (Target.ptrSize T).raw
  have hne : (Target.ptrSize T).raw ≠ 0 := by
    intro hz; simp [hz] at hnz
  exact Nat.pos_of_ne_zero hne

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem place_ne_of_two_live_place_pts_pos
    {p₁ p₂ : MrPlace} {v₁ v₂ : MrValue} {ty : _root_.MiniRust.Ty} {sz : Size} {al : Align}
    (hlay : ty.layout? T = some (.Sized sz al)) (hpos : 0 < sz.bytesNat) :
    live_place_pts T pc.env p₁ (.own 1) v₁ ty ∗
      live_place_pts T pc.env p₂ (.own 1) v₂ ty ⊢@{IProp GF}
      ⌜p₁ ≠ p₂⌝ ∗
      live_place_pts T pc.env p₁ (.own 1) v₁ ty ∗
      live_place_pts T pc.env p₂ (.own 1) v₂ ty := by
  by_cases heq : p₁ = p₂
  · subst heq
    iintro ⟨H1, H2⟩
    icases live_place_pts_combine pc.env p₁ (.own 1) (.own 1) v₁ v₂ ty $$ H1 H2 with ⟨Hcomb, _⟩
    iunfold live_place_pts at Hcomb
    icases Hcomb with ⟨%bs, _, Hraw, _⟩
    iunfold live_place_pts_raw at Hraw
    icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, _, Hsl⟩
    have hsz_eq : sz' = sz := by
      have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; rfl
    subst hsz_eq
    have hlen_pos : 0 < bs.length := by rw [hp.2.2.2.2.2.2]; exact hpos
    cases bs with
    | nil => simp at hlen_pos
    | cons b0 rest =>
      icases (live_slice_pts_cons id off (DFrac.own 1 • DFrac.own 1) b0 rest).mp $$ Hsl with ⟨Hb0, _⟩
      icases (live_byte_pts_split_dfrac (T := T) id off (.own 1) (.own 1) b0).mp $$ Hb0 with ⟨Hb1, Hb2⟩
      iunfold live_byte_pts at Hb1 Hb2
      icases Hb1 with ⟨%_, %_, %_, %_, _, _, Hb1_raw, _⟩
      icases Hb2 with ⟨%_, %_, %_, %_, _, _, Hb2_raw, _⟩
      icombine Hb1_raw Hb2_raw gives ⟨%hv, _⟩
      exact False.elim (not_valid_own_one_op hv)
  · iintro ⟨H1, H2⟩
    isplitr; · ipureintro; exact heq
    isplitl [H1]; · iexact H1
    iexact H2

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem loan_ne_of_two_live_place_pts_pos
    {ℓ₁ ℓ₂ : LLBC.Loan} {p₁ p₂ : MrPlace} {v₁ v₂ : MrValue}
    {ty : _root_.MiniRust.Ty} {sz : Size} {al : Align}
    (hlay : ty.layout? T = some (.Sized sz al)) (hpos : 0 < sz.bytesNat) :
    (ℓ₁ ↦addr p₁) ∗ (ℓ₂ ↦addr p₂) ∗
      live_place_pts T pc.env p₁ (.own 1) v₁ ty ∗
      live_place_pts T pc.env p₂ (.own 1) v₂ ty ⊢@{IProp GF}
      ⌜ℓ₁ ≠ ℓ₂⌝ ∗
      live_place_pts T pc.env p₁ (.own 1) v₁ ty ∗
      live_place_pts T pc.env p₂ (.own 1) v₂ ty := by
  iintro ⟨#Ha1, #Ha2, H1, H2⟩
  icases (place_ne_of_two_live_place_pts_pos hlay hpos) $$ [H1 H2] with ⟨%hp_ne, H1, H2⟩
  · isplitl [H1]; · iexact H1
    iexact H2
  by_cases hℓ : ℓ₁ = ℓ₂
  · subst hℓ
    ihave %hpeq := loanAddrTok_agree_wand $$ Ha1 Ha2
    exact False.elim (hp_ne hpeq)
  · isplitr; · ipureintro; exact hℓ
    isplitl [H1]; · iexact H1
    iexact H2

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem elemOwnHiPlace_ptr_inbounds_acc (H_U : HiTyRel T GF Eff pc)
    (hsized : H_U.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p : MrPlace) (x : H_U.HiTy) (v : LLBCVal) :
    let sz := sliceElemSz H_U hsized
    H_U.ownHiPlace γt p x v ∗ live_place_inbounds T p sz ⊢@{IProp GF}
      ∃ dq_al : DFrac,
        ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq_al ∗
        (ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq_al ={⊤}=∗
          ∃ v' : LLBCVal, H_U.ownHiPlace γt p x v') := by
  dsimp only
  obtain ⟨sz, al, hlay_ty, _, _⟩ := hiTyRel_sized_layout H_U hsized
  have hsz_eq : sliceElemSz H_U hsized = sz := by
    have h := sliceElem_layout H_U hsized; rw [hlay_ty] at h; cases h; rfl
  rw [hsz_eq]
  by_cases hzero : sz.bytesNat = 0
  · iintro ⟨Hown, _⟩
    have hsz0 : sz.bytes = 0 := by change (sz.raw : Int) = 0; exact_mod_cast hzero
    iexists .discard
    isplitr [Hown]
    · unfold ptr_inbounds_alive; rw [hsz0]; simp only [↓reduceIte]; itrivial
    · iintro _; imodintro; iexists v; iexact Hown
  · have hsz_pos : 0 < sz.bytesNat := Nat.pos_of_ne_zero hzero
    iintro ⟨Hown, #Hinb⟩
    icases H_U.hi_load_val_hiPlace γt p x v hsized $$ Hown with ⟨%mv, Hpts, _, Hmv⟩
    icases live_place_pts_with_alive_acc pc.env p (.own 1) mv H_U.semInterp.resolvedTy.ty
        sz al hlay_ty hsz_pos $$ Hpts with
      ⟨%id0, %kind0, %ba0, %asz0, %aal0, ⟨%hprov0, _⟩, #Hinfo0, Hraw0, Hal0, Hclose_pts0⟩
    have hinb' : live_place_inbounds (T := T) (GF := GF) p sz ⊢
        iprop(∃ id kind ba asz aal,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - ba ∧
            (p.ptr.thin_pointer.addr - ba) + sz.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by
      unfold live_place_inbounds; simp only [hzero, ↓reduceIte]; exact .rfl
    icases hinb' $$ Hinb with ⟨%id1, %kind1, %ba1, %asz1, %aal1, ⟨%hprov1, %hge1, %hle1⟩, #Hinfo1⟩
    have hid_eq : id0 = id1 := by rw [hprov0] at hprov1; cases hprov1; rfl
    subst hid_eq
    ihave %heq_info := alloc_info_agree (T := T) id0 kind0 kind1 ba0 ba1 asz0 asz1 aal0 aal1 $$
      Hinfo0 Hinfo1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq_info
    have hsz_gt : 0 < sz.bytes := by change (0 : Int) < (sz.raw : Int); exact_mod_cast hsz_pos
    have hsz_ne : sz.bytes ≠ 0 := Int.ne_of_gt hsz_gt
    have hpi_eq : ∀ dq', (ptr_inbounds_alive (T := T) (GF := GF) p.ptr.thin_pointer sz.bytes dq' : IProp GF) =
        iprop(∃ id kind ba asz aal,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - ba ∧
            (p.ptr.thin_pointer.addr - ba) + (sz.bytes.natAbs : Int) ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal ∗
          alloc_alive (T := T) id kind asz dq') := by
      intro dq'; unfold ptr_inbounds_alive; simp only [hsz_ne, hsz_gt, ↓reduceIte]
    let dq_al := scaleDFrac (.own 1) (qpMulNat sz.bytesNat hsz_pos (qp_nat_inv_default asz0.bytesNat))
    iexists dq_al
    isplitl [Hal0]
    · rw [hpi_eq dq_al]
      have hnatabs : (sz.bytes.natAbs : Int) = sz.bytes := Int.natAbs_of_nonneg (Int.le_of_lt hsz_gt)
      iexists id0, kind0, ba0, asz0, aal0
      isplitr; · ipureintro; exact ⟨hprov1, hge1, hnatabs ▸ hle1⟩
      iframe Hinfo1 Hal0
    · rw [hpi_eq dq_al]
      iintro ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', _⟩, #Hi', Hal'⟩
      have hid' : id0 = id' := by rw [hprov0] at hprov'; cases hprov'; rfl
      subst hid'
      ihave %heq' := alloc_info_agree (T := T) id0 kind0 k' ba0 ba' asz0 asz' aal0 aal' $$ Hinfo1 Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
      ihave Hpts' := Hclose_pts0 $$ Hraw0 Hal'
      imod (hi_store_val_hiPlace_top H_U γt p x mv hsized) $$ [Hpts' Hmv] with ⟨%v', Hown'⟩
      · iframe Hpts' Hmv
      imodintro; iexists v'; iexact Hown'

/-! ### 2. Standalone `OwnMutBindPlace`, `OwnPipeLeafSlot`, & `collectOuterMutLoans` Helpers -/

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ownMutBindPlace_restore_mutRef_outer {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b : MutPlaceBind T GF Eff pc) (ρ₂ : RegionVar) (innerU : SymTy)
    {H_U : HiTyRel T GF Eff pc} (hne₂ : ρ₂ ≠ .erased) (hbU : innerU.hasBorrows = false)
    (hres_U : env.resolve? innerU = some H_U)
    (hb_in : b.innerTy = .ref ρ₂ innerU .Mut)
    (hty_b : b.ty_mr = .Ptr (.Ref .Mutable H_U.semInterp.resolvedTy.pointee))
    (hal_b : b.place.aligned = true)
    (h_er_car : ctx.carrier innerU.eraseSlotTy = ctx.carrier innerU)
    (a_u : ctx.carrier innerU)
    (p_inner : MrPlace) (hal_in : p_inner.aligned = true)
    (v_inner : LLBCVal) (a_hi : H_U.HiTy)
    (hrel : bridge.rel innerU H_U hres_U a_u a_hi)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) :
    (b.loan ↦addr b.place) ∗
      live_place_pts T pc.env b.place (.own 1) (.Ptr p_inner.ptr)
        (.Ptr (.Ref .Mutable H_U.semInterp.resolvedTy.pointee)) ∗
      PlaceInboundsForTy T b.ty_mr b.place ∗
      H_U.ownHiPlace γt p_inner a_hi v_inner ∗
      PlaceInboundsFor H_U p_inner ∗
      mutNestedTicket ρ₂ b.loan 0 p_inner ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b innerU.eraseSlotTy (cast h_er_car.symm a_u)
        shrPool mutNestedTicket opaqueSpec := by
  rcases b with ⟨b_inner, b_H, b_pl, b_ln, b_ty⟩
  dsimp only at hb_in hty_b hal_b ⊢
  subst hb_in
  have hres_none : env.resolve? (.ref ρ₂ innerU .Mut) = none := by
    simp [HiTypeEnv.resolve?, resolveSymHiTyRel?.eq_def]
  have he : innerU.eraseSlotTy.eraseSlotTy = (SymTy.ref ρ₂ innerU .Mut).eraseSlotTy := by
    rw [SymTy.eraseSlotTy_idem]; symm; rw [SymTy.eraseSlotTy.eq_def]
  iintro ⟨Haddr, Hpts, Hinb_b, Hown_in, Hinb_in, Htk⟩
  iapply (ownMutBindPlace_none_intro env ctx bridge γt _ _ _ shrPool mutNestedTicket opaqueSpec
    hres_none he hal_b (.Ptr p_inner.ptr))
  isplitl [Haddr]; · iexact Haddr
  isplitl [Hpts]
  · dsimp only; rw [hty_b]; unfold liveOwnedPointeePts; dsimp only [Ty.layout?]
    cases ((PtrType.Ref .Mutable H_U.semInterp.resolvedTy.pointee).metaKind == .None) <;> iexact Hpts
  isplitl [Hinb_b]; · iexact Hinb_b
  have hbor_mut : (SymTy.ref ρ₂ innerU .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  have hne_er : (ρ₂ == .erased) = false := beq_false_of_ne hne₂
  rw [ownNestedMutTargetValCore.eq_def]
  simp only [hbor_mut, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne_er, hbU, Bool.not_false]
  split
  · rename_i H' h'; rw [hres_U] at h'; cases h'
    iexists p_inner, v_inner, a_hi
    isplitr
    · ipureintro
      refine ⟨rfl, hty_b, hal_in, ?_⟩
      simpa [cast_cast] using hrel
    isplitl [Hown_in]; · iexact Hown_in
    isplitl [Hinb_in]; · iexact Hinb_in
    iexact Htk
  · rename_i hnone; rw [hres_U] at hnone; cases hnone

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ownMutBindPlace_congr_eraseSlotTy {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b : MutPlaceBind T GF Eff pc)
    {τ₁ τ₂ : SymTy} (he₁ : τ₁.eraseSlotTy = b.innerTy.eraseSlotTy)
    (he₂ : τ₂.eraseSlotTy = b.innerTy.eraseSlotTy)
    (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂) (ha : HEq a₁ a₂)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) :
    OwnMutBindPlace env ctx bridge γt b τ₁ a₁ shrPool mutNestedTicket opaqueSpec =
      OwnMutBindPlace env ctx bridge γt b τ₂ a₂ shrPool mutNestedTicket opaqueSpec := by
  have ha_eq : cast (ctx.carrier_eq_of_eraseSlotTy_eq he₁) a₁ =
      cast (ctx.carrier_eq_of_eraseSlotTy_eq he₂) a₂ :=
    eq_of_heq ((cast_heq _ a₁).trans (ha.trans (cast_heq _ a₂).symm))
  unfold OwnMutBindPlace
  split <;> rw [dite_eq_left he₁, dite_eq_left he₂, ha_eq]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ownPipeNestedVal_ref_mut {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ ρ' : RegionVar)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (ticket : Nat → MrPlace → IProp GF)
    (subTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF) (ℓ_sub : LLBC.Loan)
    (innerU : SymTy) (a_orig : ctx.carrier (.ref ρ' innerU .Mut))
    (nestProjBinds : List (List (MutPlaceBind T GF Eff pc))) (j : Nat) :
    ownPipeNestedVal env ctx bridge opaqueSpec γt ρ shrPool ticket subTk ℓ_sub
      (.ref ρ' innerU .Mut) a_orig nestProjBinds j =
    some (OwnPipeLeafSlot env ctx bridge γt (ticket j) innerU innerU
      (cast (ctx.carrier_ref ρ' innerU .Mut) a_orig) opaqueSpec shrPool subTk ℓ_sub,
      nestProjBinds, j + 1) := by
  rw [ownPipeNestedVal.eq_def]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ownNestedMutVal_ref_mut {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId) (ρ ρ' : RegionVar)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (innerU : SymTy) (a_orig : ctx.carrier (.ref ρ' innerU .Mut))
    (b : MutPlaceBind T GF Eff pc) (nestRest : List (MutPlaceBind T GF Eff pc))
    (nestProjBinds : List (List (MutPlaceBind T GF Eff pc))) :
    ownNestedMutVal env ctx bridge opaqueSpec γt ρ shrPool mutNestedTicket
      (.ref ρ' innerU .Mut) a_orig (b :: nestRest) nestProjBinds =
    some (OwnMutBindPlace env ctx bridge γt b innerU
      (cast (ctx.carrier_ref ρ' innerU .Mut) a_orig) shrPool mutNestedTicket opaqueSpec,
      nestRest, nestProjBinds) := by
  rw [ownNestedMutVal.eq_def]

/-- `eraseSlotTy`-invariance of `HiCarrierBridge` / `env.resolve?` at `innerU`. -/
def MemSwapMutRefEraseCompat {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    (innerU : SymTy) (H_U : HiTyRel T GF Eff pc) : Prop :=
  ∀ (τ' : SymTy) (her : τ'.eraseSlotTy = innerU.eraseSlotTy),
    τ'.hasBorrows = false →
    ∃ (H' : HiTyRel T GF Eff pc) (hres' : env.resolve? τ' = some H') (hH : H' = H_U),
      ∀ (a : ctx.carrier innerU) (b : H_U.HiTy),
        (∃ hres_u, bridge.rel innerU H_U hres_u a b) →
        bridge.rel τ' H' hres' (cast (ctx.carrier_eq_of_eraseSlotTy_eq her.symm) a) (hH ▸ b)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ownPipeLeafSlot_to_ownMutBindPlace {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b_inner : MutPlaceBind T GF Eff pc)
    (innerU : SymTy) {H_U : HiTyRel T GF Eff pc}
    (hbU : innerU.hasBorrows = false) (hres_U : env.resolve? innerU = some H_U)
    (hb_in : b_inner.innerTy.eraseSlotTy = innerU.eraseSlotTy)
    (hb_nb : b_inner.innerTy.hasBorrows = false)
    (her_U : MemSwapMutRefEraseCompat env ctx bridge innerU H_U)
    (a_leaf : ctx.carrier innerU)
    (a_slot : ctx.carrier innerU.eraseSlotTy)
    (ha : HEq a_leaf a_slot)
    (ticket : MrPlace → IProp GF)
    (htk : ∀ p, ticket p ⊢@{IProp GF} ⌜p = b_inner.place⌝)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ℓ_sub : LLBC.Loan)
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF) :
    (b_inner.loan ↦addr b_inner.place) ∗
      OwnPipeLeafSlot env ctx bridge γt ticket innerU innerU a_leaf
        opaqueSpec shrPool subTicket ℓ_sub ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b_inner innerU.eraseSlotTy a_slot
        shrPool mutNestedTicket opaqueSpec := by
  rcases b_inner with ⟨b_ty_in, b_H, b_pl, b_ln, b_mr⟩
  dsimp only at hb_in hb_nb htk ⊢
  obtain ⟨H', hres', hH, hrel_er⟩ := her_U b_ty_in hb_in hb_nb
  have he_in : innerU.eraseSlotTy = innerU.eraseSlotTy := rfl
  have he_out : innerU.eraseSlotTy.eraseSlotTy = b_ty_in.eraseSlotTy :=
    (SymTy.eraseSlotTy_idem innerU).trans hb_in.symm
  have ha_eq : cast (ctx.carrier_eq_of_eraseSlotTy_eq hb_in.symm) a_leaf =
      cast (ctx.carrier_eq_of_eraseSlotTy_eq he_out) a_slot :=
    eq_of_heq ((cast_heq _ a_leaf).trans (ha.trans (cast_heq _ a_slot).symm))
  have ha_in : cast (ctx.carrier_eq_of_eraseSlotTy_eq he_in) a_leaf = a_leaf := cast_eq _ a_leaf
  unfold OwnPipeLeafSlot OwnMutBindPlace
  simp only [hbU, Bool.not_false, ↓reduceIte, ↓reduceDIte]
  split
  · rename_i H1 h1; rw [hres_U] at h1; cases h1
    split
    · rename_i H2 h2; rw [hres'] at h2; cases h2
      subst hH
      rw [dite_eq_left he_out, ← ha_eq]
      iintro ⟨#Haddr, %p_in, %v_in, %a_hi, %⟨hal_p, hrel⟩, Hown, Hinb, Htk⟩
      rw [ha_in] at hrel
      ihave %hp_eq := htk p_in $$ Htk
      subst hp_eq
      iexists v_in, a_hi
      isplitr; · ipureintro; exact ⟨hal_p, hrel_er a_leaf a_hi ⟨hres_U, hrel⟩⟩
      isplitr; · iexact Haddr
      isplitl [Hown]; · iexact Hown
      iexact Hinb
    · rename_i hnone2; rw [hres'] at hnone2; cases hnone2
  · rename_i hnone; rw [hres_U] at hnone; cases hnone

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem collectOuterMutLoansForInner_mutRef_one {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) {ρ₀ ρ₂ : RegionVar} {innerU : SymTy}
    (hne₀ : ρ₀ ≠ .erased) (hne₂ : ρ₂ ≠ .erased) (hdiff₀₂ : ρ₀ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true)
    (a_l1 : ctx.carrier (.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut))
    (cur cur₁ : CallBindCursor T GF Eff pc) (b : MutPlaceBind T GF Eff pc)
    (hpop : popCallMutBind false cur ρ₀ = (some b, cur₁)) :
    collectOuterMutLoansForInner ctx opaqueSpec γt ρ₂ false
      (.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut) a_l1 cur none =
      ([(b.loan, .ref ρ₂ innerU .Mut)],
       (popCallValBindsVal ctx opaqueSpec γt false (.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut) a_l1 cur none).2) := by
  have hbor_outer : (SymTy.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut).hasBorrows = true := by
    rw [SymTy.hasBorrows.eq_def]
  have hbor_inner : (SymTy.ref ρ₂ innerU .Mut).hasBorrows = true := by
    rw [SymTy.hasBorrows.eq_def]
  have hsh_inner : (SymTy.ref ρ₂ innerU .Mut).nestedMutShapeOk = true := by
    rw [SymTy.nestedMutShapeOk.eq_def]; exact SymTy.hasBorrows_false_imp_nestedMutShapeOk innerU hbU
  have hnoReg_all := (SymTy.hasNoRegions_iff_allRegions_nil innerU).mp hnoRegU
  have hcon_inner : (SymTy.ref ρ₂ innerU .Mut).containsRegion ρ₂ = true := by
    simp [SymTy.containsRegion, SymTy.allRegions, hnoReg_all]
  have hgb_orig : (SymTy.ref ρ₂ innerU .Mut).giveBackOrigProjTy? [ρ₂] = some (.ref ρ₂ innerU .Mut) := by
    rw [SymTy.giveBackOrigProjTy?.eq_def]; simp
  have hne₀_er : (ρ₀ == .erased) = false := beq_false_of_ne hne₀
  have hne₂_er : (ρ₂ == .erased) = false := beq_false_of_ne hne₂
  have hcond : (ρ₂ != .erased && ρ₀ != ρ₂ &&
      (SymTy.ref ρ₂ innerU .Mut).hasBorrows && (SymTy.ref ρ₂ innerU .Mut).nestedMutShapeOk &&
      (SymTy.ref ρ₂ innerU .Mut).containsRegion ρ₂) = true := by
    simp [hne₂, hdiff₀₂, hbor_inner, hsh_inner, hcon_inner]
  have hsub :
      collectOuterMutLoansForInner ctx opaqueSpec γt ρ₂ true (.ref ρ₂ innerU .Mut)
        (cast (ctx.carrier_ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut) a_l1) cur₁ none =
      ([], (popCallValBindsVal ctx opaqueSpec γt true (.ref ρ₂ innerU .Mut)
        (cast (ctx.carrier_ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut) a_l1) cur₁ none).2) := by
    rw [collectOuterMutLoansForInner.eq_def]
    simp only [Option.isSome_none, hbor_inner, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, hne₂_er]
    cases popCallMutBind true cur₁ ρ₂
    simp
  rw [collectOuterMutLoansForInner.eq_def]
  simp [hbor_outer, hne₀_er, hpop, hcond, hsub, hgb_orig]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem collectOuterMutLoans_memSwapMutRef {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info)
    {ρ₀ ρ₁ ρ₂ : RegionVar} {innerU : SymTy}
    (hsig_in : info.sig.inputs = [.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut, .ref ρ₁ (.ref ρ₂ innerU .Mut) .Mut])
    (hne₀ : ρ₀ ≠ .erased) (hne₁ : ρ₁ ≠ .erased) (hne₂ : ρ₂ ≠ .erased)
    (hdiff₀₂ : ρ₀ ≠ ρ₂) (hdiff₁₂ : ρ₁ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true)
    {cur1 cur1_2 cur2 : CallBindCursor T GF Eff pc}
    {b_x b_y : MutPlaceBind T GF Eff pc}
    (hpop0 : popCallMutBind false binds.toCursor ρ₀ = (some b_x, cur1))
    (hstep1 :
      (popCallValBindsVal ctx opaqueSpec γt false (.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut)
        (cast (by rw [hsig_in]; rfl :
          rightProdType (info.sig.inputs.map ctx.carrier) =
            (ctx.carrier (.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut) ×
             ctx.carrier (.ref ρ₁ (.ref ρ₂ innerU .Mut) .Mut))) binds.a_args).1
        binds.toCursor).2 = cur1_2)
    (hpop1 : popCallMutBind false cur1_2 ρ₁ = (some b_y, cur2)) :
    (collectOuterMutLoansForInnerList ctx opaqueSpec γt ρ₂ false info.sig.inputs
      (unpackRightProd ctx info.sig.inputs binds.a_args) binds.toCursor).1 =
      [(b_x.loan, .ref ρ₂ innerU .Mut), (b_y.loan, .ref ρ₂ innerU .Mut)] := by
  rw [mem_unpackRightProd_pair ctx hsig_in binds.a_args]
  let p := cast (by rw [hsig_in]; rfl :
    rightProdType (info.sig.inputs.map ctx.carrier) =
      (ctx.carrier (.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut) ×
       ctx.carrier (.ref ρ₁ (.ref ρ₂ innerU .Mut) .Mut))) binds.a_args
  change (collectOuterMutLoansForInnerList ctx opaqueSpec γt ρ₂ false info.sig.inputs
    [⟨_, p.1⟩, ⟨_, p.2⟩] binds.toCursor none).1 = _
  rw [hsig_in]
  rw [collectOuterMutLoansForInnerList.eq_def]; simp only [↓reduceDIte, cast_eq]
  rw [collectOuterMutLoansForInner_mutRef_one ctx opaqueSpec γt hne₀ hne₂ hdiff₀₂ hbU hnoRegU p.1
    binds.toCursor cur1 b_x hpop0]
  dsimp only
  rw [show (popCallValBindsVal ctx opaqueSpec γt false (.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut) p.1 binds.toCursor none).2 = cur1_2 from hstep1]
  rw [collectOuterMutLoansForInnerList.eq_def]; simp only [↓reduceDIte, cast_eq]
  rw [collectOuterMutLoansForInner_mutRef_one ctx opaqueSpec γt hne₁ hne₂ hdiff₁₂ hbU hnoRegU p.2
    cur1_2 cur2 b_y hpop1]
  dsimp only
  rw [collectOuterMutLoansForInnerList.eq_def]; rfl

/-! ### 3. Closure Cast Helpers & `memSwapMutRefITree` -/

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem mem_cast_swap_id_app_1 {A_in0 A_out0 A_in1 A_out1 X F_back : Type}
    (h1 : (((X × X) → _root_.ITree.ITree (termE ⊕ₑ Eff) (X × X)) ×
           ((X × X) → _root_.ITree.ITree (termE ⊕ₑ Eff) (X × X))) = F_back)
    (h2 : F_back =
      ((A_in0 → _root_.ITree.ITree (termE ⊕ₑ Eff) A_out0) ×
       (A_in1 → _root_.ITree.ITree (termE ⊕ₑ Eff) A_out1)))
    (hIn0 : (X × X) = A_in0) (hOut0 : (X × X) = A_out0)
    (hIn1 : (X × X) = A_in1) (hOut1 : (X × X) = A_out1)
    (a : A_in0) :
    (cast h2 (cast h1
      (fun (p : X × X) => (Pure.pure (p.2, p.1) : _root_.ITree.ITree (termE ⊕ₑ Eff) (X × X)),
       fun (p : X × X) => (Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (X × X))))).1 a =
      Pure.pure (cast hOut0 ((cast hIn0.symm a).2, (cast hIn0.symm a).1)) := by
  subst hIn0; subst hOut0; subst hIn1; subst hOut1; rw [cast_cast]; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem mem_cast_swap_id_app_2 {A_in0 A_out0 A_in1 A_out1 X F_back : Type}
    (h1 : (((X × X) → _root_.ITree.ITree (termE ⊕ₑ Eff) (X × X)) ×
           ((X × X) → _root_.ITree.ITree (termE ⊕ₑ Eff) (X × X))) = F_back)
    (h2 : F_back =
      ((A_in0 → _root_.ITree.ITree (termE ⊕ₑ Eff) A_out0) ×
       (A_in1 → _root_.ITree.ITree (termE ⊕ₑ Eff) A_out1)))
    (hIn0 : (X × X) = A_in0) (hOut0 : (X × X) = A_out0)
    (hIn1 : (X × X) = A_in1) (hOut1 : (X × X) = A_out1)
    (a : A_in1) :
    (cast h2 (cast h1
      (fun (p : X × X) => (Pure.pure (p.2, p.1) : _root_.ITree.ITree (termE ⊕ₑ Eff) (X × X)),
       fun (p : X × X) => (Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (X × X))))).2 a =
      Pure.pure (cast hOut1 (cast hIn1.symm a)) := by
  subst hIn0; subst hOut0; subst hIn1; subst hOut1; rw [cast_cast]; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem mem_unpackRightProd_pair_cast {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {ms : List SymTy} {τ τ' : SymTy} (h : ms = [τ, τ])
    (hc : ctx.carrier τ' = ctx.carrier τ)
    (hP : (ctx.carrier τ' × ctx.carrier τ') = rightProdType (ms.map ctx.carrier))
    (x : ctx.carrier τ' × ctx.carrier τ') :
    unpackRightProd ctx ms (cast hP x) = [⟨τ, cast hc x.1⟩, ⟨τ, cast hc x.2⟩] := by
  have hcast_prod : ∀ {A₁ B₁ A₂ B₂ : Type} (hA : A₁ = A₂) (hB : B₁ = B₂)
      (hP : (A₁ × B₁) = (A₂ × B₂)) (y : A₁ × B₁), cast hP y = (cast hA y.1, cast hB y.2) :=
    fun hA hB _ _ => by cases hA; cases hB; rfl
  subst h
  dsimp only [List.map, rightProdType, unpackRightProd]
  rw [hcast_prod hc hc hP x]

/-- Mode-2 Layer-1 `ITree` model for `core::mem::swap<&'2 mut U>(&'0 mut &'2 mut U, &'1 mut &'2 mut U)` (`Mut`).
    `bk0` (`ρ₀`, outer `x`) ends pointing to `b_y2` (`pipeIn` slot 0) and `bk1` (`ρ₁`, outer `y`)
    ends pointing to `b_x2` (`pipeIn` slot 1), so `bk2`'s pipe closure swaps `(p.1, p.2) ↦ (p.2, p.1)`
    back into `(b_x2, b_y2)` order for `MainBackClosureSpec` at `ρ₂` (`binds.nestedMutBinds ρ₂ = [b_x2, b_y2]`). -/
noncomputable def memSwapMutRefITree {krate : Crate} (fd_poly fd_inst : FunDecl)
    (adtMap : AdtCarrierMap) (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar))
    (ρ₀ ρ₁ ρ₂ : RegionVar) (innerU : SymTy)
    (hreg_nr : 2 ≤ gs.numRegions) (hty_nt : 1 ≤ gs.numTypes)
    (hreg₀ : gs.regSubst 0 = ρ₀) (hreg₁ : gs.regSubst 1 = ρ₁)
    (hty₀ : gs.tySubst 0 = .ref ρ₂ innerU .Mut)
    (hne₀ : ρ₀ ≠ .erased) (hne₁ : ρ₁ ≠ .erased) (hne₂ : ρ₂ ≠ .erased)
    (hdiff₀₁ : ρ₀ ≠ ρ₁) (hdiff₀₂ : ρ₀ ≠ ρ₂) (hdiff₁₂ : ρ₁ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true) :
    ∀ (tyCarriers : Fin fd_inst.generics.numTypes → Type)
      (constVals : Fin fd_inst.generics.numConsts → Int)
      (layouts : Fin fd_inst.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd_inst tyCarriers constVals layouts),
      let info := mode2SigInfo memSwapPolySig gs fd_poly.generics.numTraitClauses callerOutlives
      rightProdType (info.sig.inputs.map (evalHiCarrier krate fd_inst tyCarriers constVals dicts · adtMap 64)) →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          evalHiCarrier krate fd_inst tyCarriers constVals dicts info.sig.output adtMap 64 ×
          BackClosureTuple Eff krate fd_inst tyCarriers constVals dicts info adtMap
        else evalHiCarrier krate fd_inst tyCarriers constVals dicts info.sig.output adtMap 64) :=
  fun tyCarriers constVals layouts dicts a_args =>
    let ntc := fd_poly.generics.numTraitClauses
    let sig_m := memSwapMode2_sig_eq gs ntc callerOutlives ρ₀ ρ₁ ρ₂ .Mut innerU hreg_nr hty_nt
      hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
    let sl_m := memSwapMode2_slot_lists gs ntc callerOutlives ρ₀ ρ₁ ρ₂ .Mut innerU hreg_nr hty_nt
      hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
    let hin' := sig_m.1
    let hout' := sig_m.2.1
    let hmut' := sig_m.2.2.2.2.2.1
    let hni' := sig_m.2.2.2.2.2.2.1
    let hdag' := sig_m.2.2.2.2.2.2.2.2.1
    let hpi2 := sl_m.2.1
    let hpo2 := sl_m.2.2.1
    let hmi2 := sl_m.2.2.2.1
    let hmo2 := sl_m.2.2.2.2.1
    let hmi0 := sl_m.2.2.2.2.2.1
    let hmo0 := sl_m.2.2.2.2.2.2.1
    let hmi1 := sl_m.2.2.2.2.2.2.2.1
    let hmo1 := sl_m.2.2.2.2.2.2.2.2
    let pair : evalHiCarrier krate fd_inst tyCarriers constVals dicts innerU adtMap 64 ×
        evalHiCarrier krate fd_inst tyCarriers constVals dicts innerU adtMap 64 :=
      cast (by
        dsimp only [mode2SigInfo]
        rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
            Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl, hin']
        dsimp only [List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, mem_evalHiCarrier_ref_adt,
            mem_evalHiCarrier_ref_adt, mem_evalHiCarrier_ref_adt]) a_args
    let bk0 : BackRegionClosure Eff krate fd_inst tyCarriers constVals dicts
        (mode2SigInfo memSwapPolySig gs ntc callerOutlives) ρ₀ adtMap :=
      cast (by
        dsimp only [BackRegionClosure]
        have hno0 : (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.nestedInnerRegions.contains ρ₀ = false := by
          dsimp only [mode2SigInfo]
          rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
              Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl, hni']
          simp; exact hdiff₀₂
        rw [hno0]; simp only [Bool.false_eq_true, ↓reduceIte, BackSlotClosure, hmi0, hmo0]
        dsimp only [List.map, rightProdType]
        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst tyCarriers constVals layouts dicts adtMap innerU])
        (fun (_ : Unit) => (pure pair.2 : _root_.ITree.ITree (termE ⊕ₑ Eff) _))
    let bk1 : BackRegionClosure Eff krate fd_inst tyCarriers constVals dicts
        (mode2SigInfo memSwapPolySig gs ntc callerOutlives) ρ₁ adtMap :=
      cast (by
        dsimp only [BackRegionClosure]
        have hno1 : (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.nestedInnerRegions.contains ρ₁ = false := by
          dsimp only [mode2SigInfo]
          rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
              Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl, hni']
          simp; exact hdiff₁₂
        rw [hno1]; simp only [Bool.false_eq_true, ↓reduceIte, BackSlotClosure, hmi1, hmo1]
        dsimp only [List.map, rightProdType]
        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst tyCarriers constVals layouts dicts adtMap innerU])
        (fun (_ : Unit) => (pure pair.1 : _root_.ITree.ITree (termE ⊕ₑ Eff) _))
    let A_u := evalHiCarrier krate fd_inst tyCarriers constVals dicts innerU adtMap 64
    let bk2 : BackRegionClosure Eff krate fd_inst tyCarriers constVals dicts
        (mode2SigInfo memSwapPolySig gs ntc callerOutlives) ρ₂ adtMap :=
      cast (by
        dsimp only [BackRegionClosure]
        have hyes2 : (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.nestedInnerRegions.contains ρ₂ = true := by
          dsimp only [mode2SigInfo]
          rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
              Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl, hni']
          simp
        rw [hyes2]; simp only [↓reduceIte, BackSlotClosure, hpi2, hpo2, hmi2, hmo2]
        dsimp only [List.map, rightProdType]
        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst tyCarriers constVals layouts dicts adtMap innerU])
        ((fun (p : A_u × A_u) => (pure (p.2, p.1) : _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u))),
         (fun (p : A_u × A_u) => (pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u))))
    let bk_all : BackClosureTuple Eff krate fd_inst tyCarriers constVals dicts
        (mode2SigInfo memSwapPolySig gs ntc callerOutlives) adtMap :=
      cast (by
        dsimp only [BackClosureTuple]
        have hd_eq : (mode2SigInfo memSwapPolySig gs ntc callerOutlives).outlivesDagOrder = [ρ₀, ρ₁, ρ₂] := hdag'
        rw [hd_eq]; rfl) (bk0, bk1, bk2)
    let u_out : evalHiCarrier krate fd_inst tyCarriers constVals dicts
        (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.output adtMap 64 :=
      cast (by
        dsimp only [mode2SigInfo]
        rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
            Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl, hout']
        exact (mem_evalHiCarrier_unit_adt tyCarriers constVals dicts adtMap).symm) ()
    cast (by
      have hm : (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.hasNonStaticMutSignature = true := hmut'
      rw [ite_eq_left_of_eq_true _ _ (eq_true hm)])
      (pure (u_out, bk_all) : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (evalHiCarrier krate fd_inst tyCarriers constVals dicts
          (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.output adtMap 64 ×
         BackClosureTuple Eff krate fd_inst tyCarriers constVals dicts
          (mode2SigInfo memSwapPolySig gs ntc callerOutlives) adtMap))

/-! ### 4. Main Mode-2 Bridge & `CrateMode2FnEntry` Soundness -/

/-- Unconditional Mode-2 bridge lifting `memSwapLFnSpec` directly into `OwnStateSpecs.aeneasMode2FnSpec`
    for `core::mem::swap<&'2 mut U>` (`Mut`), with zero `hb_ok` bind premises. -/
theorem memSwap_mutRef_mode2FnSpec_of_core
    {krate : Crate} {fd_poly fd_inst : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar))
    (ρ₀ ρ₁ ρ₂ : RegionVar) (innerU : SymTy) (H_U : HiTyRel T GF Eff pc)
    (hreg_nr : 2 ≤ gs.numRegions) (hty_nt : 1 ≤ gs.numTypes)
    (hreg₀ : gs.regSubst 0 = ρ₀) (hreg₁ : gs.regSubst 1 = ρ₁)
    (hty₀ : gs.tySubst 0 = .ref ρ₂ innerU .Mut)
    (hne₀ : ρ₀ ≠ .erased) (hne₁ : ρ₁ ≠ .erased) (hne₂ : ρ₂ ≠ .erased)
    (hdiff₀₁ : ρ₀ ≠ ρ₁) (hdiff₀₂ : ρ₀ ≠ ρ₂) (hdiff₁₂ : ρ₁ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true)
    (hres_U : hvalid.env.resolve? innerU = some H_U)
    (her_U : MemSwapMutRefEraseCompat hvalid.env hvalid.ctx hvalid.bridge innerU H_U)
    (hsized_U : H_U.semInterp.resolvedTy.pointee.layout.isSized = true)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
      (mode2SigInfo memSwapPolySig gs fd_poly.generics.numTraitClauses callerOutlives))
    (func : Function) (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
        (p_x p_y : MrPlace) (a_x a_y : H_T.HiTy) (v_x v_y : LLBCVal)
        (Ψ : Unit × H_T.HiTy × H_T.HiTy → IProp GF),
      ⌜H_T.semInterp.resolvedTy.ty = .Ptr (.Ref .Mutable H_U.semInterp.resolvedTy.pointee) ∧
        H_T.semInterp.resolvedTy.pointee = (safeRefResolvedTy T .Mutable H_U.semInterp.resolvedTy.pointee).pointee⌝ -∗
      lfn_wp pc TermPost func (memSwapLFnSpec MSpecs TermPost H_T hsized p_x p_y a_x a_y v_x v_y Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasMode2FnSpec MSpecs TermPost hvalid memSwapPolySig gs fd_poly.generics.numTraitClauses
          callerOutlives
          (fun a_args =>
            cast (mem_mode2_itree_eq hvalid hadt memSwapPolySig gs callerOutlives)
              (memSwapMutRefITree fd_poly fd_inst adtMap gs callerOutlives ρ₀ ρ₁ ρ₂ innerU
                hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) a_args)))
          binds opaqueSpec) := by
  let ntc := fd_poly.generics.numTraitClauses
  let info := mode2SigInfo memSwapPolySig gs ntc callerOutlives
  have sig_m := memSwapMode2_sig_eq gs ntc callerOutlives ρ₀ ρ₁ ρ₂ .Mut innerU hreg_nr hty_nt
    hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
  have sl_m := memSwapMode2_slot_lists gs ntc callerOutlives ρ₀ ρ₁ ρ₂ .Mut innerU hreg_nr hty_nt
    hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
  have hsig_in : info.sig.inputs = [.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut, .ref ρ₁ (.ref ρ₂ innerU .Mut) .Mut] := sig_m.1
  have hsig_out : info.sig.output = .unit := sig_m.2.1
  have hact_eq : info.sig.activeRegions = [ρ₀, ρ₁, ρ₂] := sig_m.2.2.2.1
  have hmut_true : info.sig.hasNonStaticMutSignature = true := sig_m.2.2.2.2.2.1
  have hni_eq : info.sig.nestedInnerRegions = [ρ₂] := sig_m.2.2.2.2.2.2.1
  have hdag_eq : info.outlivesDagOrder = [ρ₀, ρ₁, ρ₂] := sig_m.2.2.2.2.2.2.2.2.1
  have hno_ni0 : info.sig.nestedInnerRegions.contains ρ₀ = false := by rw [hni_eq]; simp; exact hdiff₀₂
  have hno_ni1 : info.sig.nestedInnerRegions.contains ρ₁ = false := by rw [hni_eq]; simp; exact hdiff₁₂
  have hyes_ni2 : info.sig.nestedInnerRegions.contains ρ₂ = true := by rw [hni_eq]; simp
  have hpi2 : pipeInSlotTysAt info ρ₂ = [innerU.eraseSlotTy, innerU.eraseSlotTy] := sl_m.2.1
  have hpo2 : pipeOutSlotTysAt info ρ₂ = [innerU.eraseSlotTy, innerU.eraseSlotTy] := sl_m.2.2.1
  have hmi2 : mainInSlotTysAt info ρ₂ = [innerU.eraseSlotTy, innerU.eraseSlotTy] := sl_m.2.2.2.1
  have hmo2 : mainOutSlotTysAt info ρ₂ = [innerU.eraseSlotTy, innerU.eraseSlotTy] := sl_m.2.2.2.2.1
  have hmi0 : mainInSlotTysAt info ρ₀ = [] := sl_m.2.2.2.2.2.1
  have hmo0 : mainOutSlotTysAt info ρ₀ = [innerU.eraseSlotTy] := sl_m.2.2.2.2.2.2.1
  have hmi1 : mainInSlotTysAt info ρ₁ = [] := sl_m.2.2.2.2.2.2.2.1
  have hmo1 : mainOutSlotTysAt info ρ₁ = [innerU.eraseSlotTy] := sl_m.2.2.2.2.2.2.2.2
  have hbor_ref : (SymTy.ref ρ₂ innerU .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  have hb_unit : (SymTy.unit).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]; rfl
  iintro Hcore
  unfold lfn_wp live_fn_wp
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %arg_vals %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs_fr Hdst Hcont
  iunfold aeneasMode2FnSpec at Hpre
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨Hargs_own, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_2 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt arg_vals
      (.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut) (.ref ρ₁ (.ref ρ₂ innerU .Mut) .Mut) hsig_in) $$ Hargs_own with
    ⟨%mv0, %ty0, %mv1, %ty1, %hargs_eq, %hrem_ok, H0, H1⟩
  subst hargs_eq
  cases hpop0 : popCallMutBind false binds.toCursor ρ₀ with
  | mk obx cur1 =>
    cases obx with
    | none =>
      icases (mem_ownCallValCore_ref_mut_nested_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt ρ₀ (.ref ρ₂ innerU .Mut) _ mv0 ty0 binds.toCursor cur1 hne₀ hpop0) $$ H0 with %hf
      exact False.elim hf
    | some b_x =>
      icases (mem_ownCallValCore_ref_mut_nested hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt ρ₀ (.ref ρ₂ innerU .Mut) _ mv0 ty0 binds.toCursor cur1 b_x hne₀ hbor_ref hpop0) $$ H0 with
        ⟨%pt0, %mv_in0, %⟨hmv0_eq, hty0_eq, hlay_in_x, hal_x, hb_x_in, _, _, _⟩, #Haddr_x, Hpts_x, #Hinb_x, Hinner0⟩
      subst hmv0_eq; subst hty0_eq
      cases hpop0_2 : popCallMutBind true cur1 ρ₂ with
      | mk obx2 cur1_2 =>
        cases obx2 with
        | none =>
          icases (mem_ownCallValCore_ref_mut_underMut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
              γt ρ₂ innerU _ mv_in0 b_x.ty_mr cur1 cur1_2 hne₂ hpop0_2) $$ Hinner0 with %hf
          exact False.elim hf
        | some b_x2 =>
          icases (mem_ownCallValCore_ref_mut_underMut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
              γt ρ₂ innerU _ mv_in0 b_x.ty_mr cur1 cur1_2 b_x2 hne₂ hbU hpop0_2 hres_U) $$ Hinner0 with
            ⟨%v_x2, %a_hi_x2, %⟨hmv_in0, hty_in0_eq, hal_x2, hb_x2_er, hb_x2_nb, _, hrel_x2⟩,
              #Haddr_x2, Hown_x2, #Hinb_x2⟩
          subst hmv_in0
          have hstep1 :
              (popCallValBindsVal hvalid.ctx opaqueSpec γt false
                (.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut)
                (cast (by rw [hsig_in]; rfl :
                  rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
                    (hvalid.ctx.carrier (.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut) ×
                     hvalid.ctx.carrier (.ref ρ₁ (.ref ρ₂ innerU .Mut) .Mut))) binds.a_args).1
                binds.toCursor).2 = cur1_2 := by
            rw [mem_popCallValBindsVal_ref_mut_nested _ _ _ _ _ hne₀ hbor_ref hpop0,
                popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ cur1 hne₂ hbU, hpop0_2]
          irevert H1; rw [hstep1]; iintro H1
          cases hpop1 : popCallMutBind false cur1_2 ρ₁ with
          | mk oby cur2 =>
            cases oby with
            | none =>
              icases (mem_ownCallValCore_ref_mut_nested_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt ρ₁ (.ref ρ₂ innerU .Mut) _ mv1 ty1 cur1_2 cur2 hne₁ hpop1) $$ H1 with %hf
              exact False.elim hf
            | some b_y =>
              icases (mem_ownCallValCore_ref_mut_nested hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt ρ₁ (.ref ρ₂ innerU .Mut) _ mv1 ty1 cur1_2 cur2 b_y hne₁ hbor_ref hpop1) $$ H1 with
                ⟨%pt1, %mv_in1, %⟨hmv1_eq, hty1_eq, hlay_in_y, hal_y, hb_y_in, _, _, _⟩, #Haddr_y, Hpts_y, #Hinb_y, Hinner1⟩
              subst hmv1_eq; subst hty1_eq
              cases hpop1_2 : popCallMutBind true cur2 ρ₂ with
              | mk oby2 cur_end =>
                cases oby2 with
                | none =>
                  icases (mem_ownCallValCore_ref_mut_underMut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                      γt ρ₂ innerU _ mv_in1 b_y.ty_mr cur2 cur_end hne₂ hpop1_2) $$ Hinner1 with %hf
                  exact False.elim hf
                | some b_y2 =>
                  icases (mem_ownCallValCore_ref_mut_underMut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                      γt ρ₂ innerU _ mv_in1 b_y.ty_mr cur2 cur_end b_y2 hne₂ hbU hpop1_2 hres_U) $$ Hinner1 with
                    ⟨%v_y2, %a_hi_y2, %⟨hmv_in1, hty_in1_eq, hal_y2, hb_y2_er, hb_y2_nb, _, hrel_y2⟩,
                      #Haddr_y2, Hown_y2, #Hinb_y2⟩
                  subst hmv_in1
                  have hrem' : ∀ r, cur_end.mutBinds r = [] ∧ cur_end.nestedMutBinds r = [] ∧
                      cur_end.shrBinds r = [] ∧ cur_end.compoundShrBinds r = [] ∧
                      cur_end.projMutBinds r = [] ∧ cur_end.nestedProjMutBinds r = [] := by
                    have h := hrem_ok.2.2
                    rw [hstep1,
                        mem_popCallValBindsVal_ref_mut_nested _ _ _ _ cur1_2 hne₁ hbor_ref hpop1,
                        popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ cur2 hne₂ hbU, hpop1_2] at h
                    exact h
                  have hf0 := popCallMutBind_false_fields hpop0
                  have hf02 := popCallMutBind_true_fields hpop0_2
                  have hf1 := popCallMutBind_false_fields hpop1
                  have hf12 := popCallMutBind_true_fields hpop1_2
                  have hshr_nil : ∀ r, binds.shrBinds r = [] := fun r =>
                    ((congrFun (hf12.2.1.trans (hf1.2.1.trans (hf02.2.1.trans hf0.2.1))) r).symm).trans
                      (hrem' r).2.2.1
                  have hcomp_nil : ∀ r, binds.compoundShrBinds r = [] := fun r =>
                    ((congrFun (hf12.2.2.1.trans (hf1.2.2.1.trans (hf02.2.2.1.trans hf0.2.2.1))) r).symm).trans
                      (hrem' r).2.2.2.1
                  have hproj_nil : ∀ r, binds.projMutBinds r = [] := fun r =>
                    ((congrFun (hf12.2.2.2.1.trans (hf1.2.2.2.1.trans (hf02.2.2.2.1.trans hf0.2.2.2.1))) r).symm).trans
                      (hrem' r).2.2.2.2.1
                  have hnest_proj_nil : ∀ r, binds.nestedProjMutBinds r = [] := fun r =>
                    ((congrFun (hf12.2.2.2.2.trans (hf1.2.2.2.2.trans (hf02.2.2.2.2.trans hf0.2.2.2.2))) r).symm).trans
                      (hrem' r).2.2.2.2.2
                  have hmut0_eq : binds.mutBinds ρ₀ = [b_x] := by
                    unfold popCallMutBind AeneasCallBinds.toCursor at hpop0; dsimp only at hpop0
                    cases h0 : binds.mutBinds ρ₀ with
                    | nil => rw [h0] at hpop0; cases hpop0
                    | cons bx' tl0 =>
                      rw [h0] at hpop0; dsimp only at hpop0; injection hpop0 with hbx' hc1
                      have hcur1_1 : cur1_2.mutBinds ρ₀ = cur1.mutBinds ρ₀ := congrFun hf02.1 ρ₀
                      have hcur2_1 : cur2.mutBinds ρ₀ = cur1_2.mutBinds ρ₀ := by
                        unfold popCallMutBind at hpop1
                        cases hm1 : cur1_2.mutBinds ρ₁ with
                        | nil => rw [hm1] at hpop1; cases hpop1
                        | cons _ _ => rw [hm1] at hpop1; cases hpop1; simp [beq_false_of_ne hdiff₀₁]
                      have hce : cur_end.mutBinds ρ₀ = cur2.mutBinds ρ₀ := congrFun hf12.1 ρ₀
                      have h0' := (hrem' ρ₀).1; rw [hce, hcur2_1, hcur1_1, ← hc1] at h0'
                      simp only [beq_self_eq_true, ↓reduceIte] at h0'
                      cases hbx'; subst h0'; rfl
                  have hmut1_eq : binds.mutBinds ρ₁ = [b_y] := by
                    have hc1_1 : cur1.mutBinds ρ₁ = binds.mutBinds ρ₁ := by
                      unfold popCallMutBind AeneasCallBinds.toCursor at hpop0; dsimp only at hpop0
                      cases h0 : binds.mutBinds ρ₀ <;> rw [h0] at hpop0 <;> cases hpop0; simp [beq_false_of_ne hdiff₀₁.symm]
                    have hc12_1 : cur1_2.mutBinds ρ₁ = cur1.mutBinds ρ₁ := congrFun hf02.1 ρ₁
                    unfold popCallMutBind at hpop1
                    cases hm1 : cur1_2.mutBinds ρ₁ with
                    | nil => rw [hm1] at hpop1; cases hpop1
                    | cons by' tl1 =>
                      rw [hm1] at hpop1; dsimp only at hpop1; injection hpop1 with hby' hc2
                      have hce : cur_end.mutBinds ρ₁ = cur2.mutBinds ρ₁ := congrFun hf12.1 ρ₁
                      have h1' := (hrem' ρ₁).1; rw [hce, ← hc2] at h1'
                      simp only [beq_self_eq_true, ↓reduceIte] at h1'
                      cases hby'; subst h1'; rw [← hc1_1, ← hc12_1, hm1]
                  have hmut2_eq : binds.mutBinds ρ₂ = [] := by
                    have hc1 : cur1.mutBinds ρ₂ = binds.mutBinds ρ₂ := by
                      unfold popCallMutBind AeneasCallBinds.toCursor at hpop0; dsimp only at hpop0
                      cases h0 : binds.mutBinds ρ₀ <;> rw [h0] at hpop0 <;> cases hpop0; simp [beq_false_of_ne hdiff₀₂.symm]
                    have hc12 : cur1_2.mutBinds ρ₂ = cur1.mutBinds ρ₂ := congrFun hf02.1 ρ₂
                    have hc2 : cur2.mutBinds ρ₂ = cur1_2.mutBinds ρ₂ := by
                      unfold popCallMutBind at hpop1
                      cases hm1 : cur1_2.mutBinds ρ₁ <;> rw [hm1] at hpop1 <;> cases hpop1; simp [beq_false_of_ne hdiff₁₂.symm]
                    have hce : cur_end.mutBinds ρ₂ = cur2.mutBinds ρ₂ := congrFun hf12.1 ρ₂
                    have hr2 := (hrem' ρ₂).1; rwa [hce, hc2, hc12, hc1] at hr2
                  have hnest_nil : ∀ r, r = ρ₀ ∨ r = ρ₁ → binds.nestedMutBinds r = [] := fun r hr => by
                    have hne_r2 : r ≠ ρ₂ := hr.elim (fun h => h ▸ hdiff₀₂) (fun h => h ▸ hdiff₁₂)
                    have ha : cur1.nestedMutBinds r = binds.nestedMutBinds r := congrFun hf0.1 r
                    have hb : cur1_2.nestedMutBinds r = cur1.nestedMutBinds r := by
                      unfold popCallMutBind at hpop0_2
                      cases hs : cur1.nestedMutBinds ρ₂ <;> rw [hs] at hpop0_2 <;> cases hpop0_2; simp [beq_false_of_ne hne_r2]
                    have hc : cur2.nestedMutBinds r = cur1_2.nestedMutBinds r := congrFun hf1.1 r
                    have hd : cur_end.nestedMutBinds r = cur2.nestedMutBinds r := by
                      unfold popCallMutBind at hpop1_2
                      cases hs : cur2.nestedMutBinds ρ₂ <;> rw [hs] at hpop1_2 <;> cases hpop1_2; simp [beq_false_of_ne hne_r2]
                    have hr' := (hrem' r).2.1; rwa [hd, hc, hb, ha] at hr'
                  have hnest2_eq : binds.nestedMutBinds ρ₂ = [b_x2, b_y2] := by
                    have ha : cur1.nestedMutBinds ρ₂ = binds.nestedMutBinds ρ₂ := congrFun hf0.1 ρ₂
                    have hc : cur2.nestedMutBinds ρ₂ = cur1_2.nestedMutBinds ρ₂ := congrFun hf1.1 ρ₂
                    unfold popCallMutBind at hpop0_2
                    cases hs0 : cur1.nestedMutBinds ρ₂ with
                    | nil => rw [hs0] at hpop0_2; cases hpop0_2
                    | cons bx2' tl0 =>
                      rw [hs0] at hpop0_2; dsimp only at hpop0_2; injection hpop0_2 with hbx2' hc12
                      unfold popCallMutBind at hpop1_2
                      cases hs1 : cur2.nestedMutBinds ρ₂ with
                      | nil => rw [hs1] at hpop1_2; cases hpop1_2
                      | cons by2' tl1 =>
                        rw [hs1] at hpop1_2; dsimp only at hpop1_2; injection hpop1_2 with hby2' hce
                        have h2' := (hrem' ρ₂).2.1; rw [← hce] at h2'
                        simp only [beq_self_eq_true, ↓reduceIte] at h2'
                        rw [hc, ← hc12] at hs1; simp only [beq_self_eq_true, ↓reduceIte] at hs1
                        cases hbx2'; cases hby2'; subst h2'; rw [← ha, hs0, hs1]
                  obtain ⟨sz_U, al_U, hlay_U_pt, hpt_U, _⟩ := hiTyRel_sized_layout H_U hsized_U
                  have hpwf_U : H_U.semInterp.resolvedTy.pointee.checkWf T pc.env.prog = .ok () :=
                    H_U.semInterp.tyWf.pointee_wf
                  have hmk_U : H_U.semInterp.resolvedTy.pointee.layout.metaKind = .None := by rw [hpt_U]; rfl
                  have hl_mut_U : (Ty.Ptr (.Ref .Mutable H_U.semInterp.resolvedTy.pointee)).layout? T =
                      some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
                    simp [Ty.layout?, PtrType.metaKind, hmk_U]
                  have hlay_ptr0 : pt0.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T) := by
                    rw [hty_in0_eq, hl_mut_U] at hlay_in_x; injection hlay_in_x with h1; exact h1.symm
                  have hlay_ptr1 : pt1.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T) := by
                    rw [hty_in1_eq, hl_mut_U] at hlay_in_y; injection hlay_in_y with h1; exact h1.symm
                  have h_inb_ptr : ∀ (p : MrPlace) (ty : _root_.MiniRust.Ty),
                      ty = .Ptr (.Ref .Mutable H_U.semInterp.resolvedTy.pointee) →
                      (PlaceInboundsForTy T ty p ⊢@{IProp GF}
                        ⌜SizedPlaceAddrBounds T p (Target.ptrSize T) (Target.ptrAlign T)⌝ ∗
                        live_place_inbounds T p (Target.ptrSize T)) := by
                    intro p ty hty; subst hty; unfold PlaceInboundsForTy; rw [hl_mut_U]
                  icases (h_inb_ptr b_x.place b_x.ty_mr hty_in0_eq) $$ Hinb_x with ⟨%hsb_x, #Hinb_x_sz⟩
                  icases (h_inb_ptr b_y.place b_y.ty_mr hty_in1_eq) $$ Hinb_y with ⟨_, #Hinb_y_sz⟩
                  have hptr_pos : 0 < (Target.ptrSize T).bytesNat :=
                    ptrSize_bytesNat_pos_of_inBounds hsb_x.2.2
                  irevert Hpts_x; rw [hty_in0_eq]; dsimp only [liveOwnedPointeePts]; iintro Hpts_x
                  irevert Hpts_y; rw [hty_in1_eq]; dsimp only [liveOwnedPointeePts]; iintro Hpts_y
                  icases (loan_ne_of_two_live_place_pts_pos hl_mut_U hptr_pos) $$
                    [Hpts_x Hpts_y] with ⟨%hloan_ne, Hpts_x, Hpts_y⟩
                  · isplitr; · iexact Haddr_x
                    isplitr; · iexact Haddr_y
                    isplitl [Hpts_x]; · iexact Hpts_x
                    iexact Hpts_y
                  icases (placeInboundsFor_sized_live hsized_U b_x2.place) $$ Hinb_x2 with #Hinb_x2_sz
                  icases (placeInboundsFor_sized_live hsized_U b_y2.place) $$ Hinb_y2 with #Hinb_y2_sz
                  icases (elemOwnHiPlace_ptr_inbounds_acc H_U hsized_U γt b_x2.place a_hi_x2 v_x2) $$
                    [Hown_x2] with ⟨%dq_x2, Hal_x2, Hclose_x2⟩
                  · isplitl [Hown_x2]; · iexact Hown_x2
                    iexact Hinb_x2_sz
                  icases (elemOwnHiPlace_ptr_inbounds_acc H_U hsized_U γt b_y2.place a_hi_y2 v_y2) $$
                    [Hown_y2] with ⟨%dq_y2, Hal_y2, Hclose_y2⟩
                  · isplitl [Hown_y2]; · iexact Hown_y2
                    iexact Hinb_y2_sz
                  have hsz_U_eq : sliceElemSz H_U hsized_U = sz_U := by
                    have h := sliceElem_layout H_U hsized_U; rw [hlay_U_pt] at h; cases h; rfl
                  irevert Hal_x2 Hclose_x2 Hal_y2 Hclose_y2; rw [hsz_U_eq]
                  iintro Hal_x2 Hclose_x2 Hal_y2 Hclose_y2
                  let a_in_pair : hvalid.ctx.carrier innerU × hvalid.ctx.carrier innerU :=
                    cast (by rw [hsig_in]; simp [rightProdType, PolyTyCtx.carrier_ref]) binds.a_args
                  have hc_adt_in :
                      rightProdType ((mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.inputs.map
                        (evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts · adtMap 64)) =
                      (evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64 ×
                       evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64) := by
                    dsimp only [mode2SigInfo]
                    rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
                        Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl,
                      show Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives = info.sig from rfl, hsig_in]
                    dsimp only [List.map, rightProdType]
                    rw [mem_evalHiCarrier_ref_adt, mem_evalHiCarrier_ref_adt,
                        mem_evalHiCarrier_ref_adt, mem_evalHiCarrier_ref_adt]
                  have h_adt_er : evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                      innerU.eraseSlotTy hvalid.ctx.adtMap 64 = hvalid.ctx.carrier innerU :=
                    evalHiCarrier_eraseSlotTy_eq krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                        hvalid.ctx.layouts hvalid.ctx.dicts hvalid.ctx.adtMap innerU
                  have hbk_type :
                      ((Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU)) ×
                       (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU)) ×
                       (((hvalid.ctx.carrier innerU × hvalid.ctx.carrier innerU) →
                          _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU × hvalid.ctx.carrier innerU)) ×
                        ((hvalid.ctx.carrier innerU × hvalid.ctx.carrier innerU) →
                          _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU × hvalid.ctx.carrier innerU)))) =
                      BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by
                    dsimp only [BackClosureTuple]
                    rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                    simp only [hno_ni0, hno_ni1, hyes_ni2, Bool.false_eq_true, ↓reduceIte, BackSlotClosure,
                      hmi0, hmo0, hmi1, hmo1, hpi2, hpo2, hmi2, hmo2]
                    dsimp only [List.map, rightProdType]
                    rw [h_adt_er]
                  let A_u := hvalid.ctx.carrier innerU
                  let bk_raw : BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                      hvalid.ctx.dicts info hvalid.ctx.adtMap :=
                    cast hbk_type
                      ((fun (_ : Unit) => (pure a_in_pair.2 : _root_.ITree.ITree (termE ⊕ₑ Eff) A_u)),
                       (fun (_ : Unit) => (pure a_in_pair.1 : _root_.ITree.ITree (termE ⊕ₑ Eff) A_u)),
                       ((fun (p : A_u × A_u) => (pure (p.2, p.1) : _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u))),
                        (fun (p : A_u × A_u) => (pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u)))))
                  let res_val :
                      (if info.sig.hasNonStaticMutSignature then
                        hvalid.ctx.carrier info.sig.output ×
                        BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
                      else hvalid.ctx.carrier info.sig.output) :=
                    cast (by simp [hmut_true])
                      ((cast (by rw [hsig_out, PolyTyCtx.carrier_unit]) () : hvalid.ctx.carrier info.sig.output), bk_raw)
                  have hit_eq :
                      (cast (mem_mode2_itree_eq hvalid hadt memSwapPolySig gs callerOutlives)
                        (memSwapMutRefITree fd_poly fd_inst adtMap gs callerOutlives ρ₀ ρ₁ ρ₂ innerU
                          hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
                          hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                          (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args))) =
                        pure res_val := by
                    unfold memSwapMutRefITree
                    dsimp only
                    rw [cast_cast]
                    have hc_pair := mem_cast_prod_compat
                      (B := evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64)
                      (C := evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64)
                      (D := A_u) (E := A_u)
                      hc_adt_in
                      ((mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives).symm.trans
                        (by rw [hsig_in]; simp [rightProdType, PolyTyCtx.carrier_ref]; rfl))
                      (by dsimp only [A_u]; unfold PolyTyCtx.carrier; rw [hadt])
                      (by dsimp only [A_u]; unfold PolyTyCtx.carrier; rw [hadt])
                      (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args)
                    have h_out_eq : evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                        info.sig.output adtMap 64 = hvalid.ctx.carrier info.sig.output := by
                      unfold PolyTyCtx.carrier; rw [hadt]
                    have h_bk_adt_eq : BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                        hvalid.ctx.dicts info adtMap =
                        BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                          hvalid.ctx.dicts info hvalid.ctx.adtMap := by
                      rw [hadt]
                    have h_it_ret_eq :
                        (hvalid.ctx.carrier info.sig.output ×
                          BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                            hvalid.ctx.dicts info hvalid.ctx.adtMap) =
                        (if info.sig.hasNonStaticMutSignature then
                          hvalid.ctx.carrier info.sig.output ×
                          BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                            hvalid.ctx.dicts info hvalid.ctx.adtMap
                        else hvalid.ctx.carrier info.sig.output) := by
                      simp [hmut_true]
                    refine mem_cast_itree_pair_eq _ h_out_eq h_bk_adt_eq h_it_ret_eq _ _ _ _ ?_ ?_
                    · have h_u_eq : evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                          info.sig.output adtMap 64 = Unit := by
                        rw [hsig_out]
                        exact mem_evalHiCarrier_unit_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap
                      exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
                    · dsimp only [bk_raw]
                      have h_inner_eq : (evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64) =
                          A_u := by dsimp only [A_u]; unfold PolyTyCtx.carrier; rw [hadt]
                      have h_tup_t :
                          (BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₀ adtMap ×
                           BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₁ adtMap ×
                           BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₂ adtMap) =
                          BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info adtMap := by
                        dsimp only [BackClosureTuple]; rw [hdag_eq]; rfl
                      have h_b0_t : BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₀ adtMap =
                          (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) A_u) := by
                        dsimp only [BackRegionClosure]
                        simp only [hno_ni0, Bool.false_eq_true, ↓reduceIte, BackSlotClosure, hmi0, hmo0]
                        dsimp only [List.map, rightProdType]
                        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts adtMap innerU]
                        dsimp only [A_u]; unfold PolyTyCtx.carrier; rw [hadt]
                      have h_b1_t : BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₁ adtMap =
                          (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) A_u) := by
                        dsimp only [BackRegionClosure]
                        simp only [hno_ni1, Bool.false_eq_true, ↓reduceIte, BackSlotClosure, hmi1, hmo1]
                        dsimp only [List.map, rightProdType]
                        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts adtMap innerU]
                        dsimp only [A_u]; unfold PolyTyCtx.carrier; rw [hadt]
                      have h_b2_t : BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₂ adtMap =
                          (((A_u × A_u) → _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u)) ×
                           ((A_u × A_u) → _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u))) := by
                        dsimp only [BackRegionClosure]
                        simp only [hyes_ni2, ↓reduceIte, BackSlotClosure, hpi2, hpo2, hmi2, hmo2]
                        dsimp only [List.map, rightProdType]
                        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts adtMap innerU]
                        dsimp only [A_u]; unfold PolyTyCtx.carrier; rw [hadt]
                      have hc2_eq : cast h_inner_eq
                          (cast hc_adt_in (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args)).2 =
                          a_in_pair.2 :=
                        hc_pair.2.trans (by dsimp only [a_in_pair]; rw [cast_cast])
                      have hc1_eq : cast h_inner_eq
                          (cast hc_adt_in (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args)).1 =
                          a_in_pair.1 :=
                        hc_pair.1.trans (by dsimp only [a_in_pair]; rw [cast_cast])
                      let X0 := evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64
                      have h_b2_x0 : BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₂ adtMap =
                          (((X0 × X0) → _root_.ITree.ITree (termE ⊕ₑ Eff) (X0 × X0)) ×
                           ((X0 × X0) → _root_.ITree.ITree (termE ⊕ₑ Eff) (X0 × X0))) := by
                        dsimp only [BackRegionClosure]
                        simp only [hyes_ni2, ↓reduceIte, BackSlotClosure, hpi2, hpo2, hmi2, hmo2]
                        dsimp only [List.map, rightProdType]
                        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts adtMap innerU]
                      have h_sw2_heq :
                          HEq (cast h_b2_x0.symm
                            ((fun (p : X0 × X0) => (_root_.Pure.pure (p.2, p.1) : _root_.ITree.ITree (termE ⊕ₑ Eff) (X0 × X0))),
                             (fun (p : X0 × X0) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (X0 × X0)))))
                            ((fun (p : A_u × A_u) => (_root_.Pure.pure (p.2, p.1) : _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u))),
                             (fun (p : A_u × A_u) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u)))) := by
                        have heq_f : ∀ {X Y : Type} (hXY : X = Y),
                            HEq ((fun (p : X × X) => (_root_.Pure.pure (p.2, p.1) : _root_.ITree.ITree (termE ⊕ₑ Eff) (X × X))),
                                 (fun (p : X × X) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (X × X))))
                                ((fun (p : Y × Y) => (_root_.Pure.pure (p.2, p.1) : _root_.ITree.ITree (termE ⊕ₑ Eff) (Y × Y))),
                                 (fun (p : Y × Y) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (Y × Y)))) := by
                          intro X Y hXY; subst hXY; exact HEq.rfl
                        refine (cast_heq h_b2_x0.symm _).trans ?_
                        exact heq_f h_inner_eq
                      exact mem_cast_triple_eq_of_heq h_tup_t h_bk_adt_eq hbk_type h_b0_t h_b1_t h_b2_t
                        (mem_cast_bk1_heq _ h_inner_eq
                          (cast hc_adt_in (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args)).2
                          a_in_pair.2 hc2_eq)
                        (mem_cast_bk1_heq _ h_inner_eq
                          (cast hc_adt_in (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args)).1
                          a_in_pair.1 hc1_eq)
                        h_sw2_heq
                  irevert Hwp; rw [hit_eq, wpWith_pure]; iintro Hwp
                  iapply threadWP_fupd
                  imod Hwp with Hψ_it
                  imodintro
                  let Φ_p := (aeneasMode2FnSpec MSpecs TermPost hvalid memSwapPolySig gs ntc callerOutlives
                    (fun a_args =>
                      cast (mem_mode2_itree_eq hvalid hadt memSwapPolySig gs callerOutlives)
                        (memSwapMutRefITree fd_poly fd_inst adtMap gs callerOutlives ρ₀ ρ₁ ρ₂ innerU
                          hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
                          hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                          (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) a_args)))
                    binds opaqueSpec).Post γt
                  iapply (memSwapMode2_run_outer_core MSpecs TermPost func hargs_fn .Mutable
                    H_U.semInterp.resolvedTy.pointee hpt_U hpwf_U b_x b_y b_x2.place.ptr b_y2.place.ptr
                    pt0 pt1 hlay_ptr0 hlay_ptr1 hal_x hal_y dq_x2 dq_y2
                    γt F tid callers caller_fr nb ub caller_ret_ptr st up callee_fr ret_ptr arg_ptrs
                    callee_ret_ty hp (fun _ => binds.Ψ res_val) (pure ())
                    (by intro γt'; rw [wpWith_pure, mem_swap_itree, wpWith_pure])
                    Φ_p) $$ [Hcore] [Hclose_x2 Hclose_y2] Hpool Hpool_u [Hψ_it]
                    Hpts_x Hpts_y Hinb_x_sz Hinb_y_sz Hal_x2 Hal_y2 Hret Hargs_fr Hdst Hcont
                  · iintro %H_T %hsized %p_x %p_y %a_x %a_y %v_x %v_y %Ψ %hH_T
                    unfold lfn_wp live_fn_wp
                    iapply Hcore $$ %H_T %hsized %p_x %p_y %a_x %a_y %v_x %v_y %Ψ []
                    ipureintro; exact hH_T
                  · iintro %rv ⟨%hrv, Hpool_u', Hpts_x', Hpts_y', Hal_x', Hal_y', Hψ_it⟩
                    ihave Hclose_x2' := Hclose_x2 $$ Hal_x'
                    imod Hclose_x2' with ⟨%v_x2', Hown_x2'⟩
                    ihave Hclose_y2' := Hclose_y2 $$ Hal_y'
                    imod Hclose_y2' with ⟨%v_y2', Hown_y2'⟩
                    imodintro
                    let shrPool0 : RegionVar → List (ShrPlaceBind T GF Eff pc) :=
                      fun r => binds.shrBinds r ++ ({} : CallBindCursor T GF Eff pc).shrBinds r
                    let tkFn : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF :=
                      fun r ℓ j p =>
                        if r == ρ₂ && j == 0 then
                          (if ℓ == b_x.loan then iprop(⌜p = b_y2.place⌝)
                           else if ℓ == b_y.loan then iprop(⌜p = b_x2.place⌝)
                           else iprop(⌜False⌝))
                        else iprop(emp)
                    let wireFn : RegionVar → Nat → (τ : SymTy) → hvalid.ctx.carrier τ → IProp GF :=
                      fun ρ k τ a =>
                        if ρ == ρ₂ then
                          (if k == 0 then
                             OwnMutBindPlace hvalid.env hvalid.ctx hvalid.bridge γt b_x2 τ a shrPool0 tkFn opaqueSpec
                           else if k == 1 then
                             OwnMutBindPlace hvalid.env hvalid.ctx hvalid.bridge γt b_y2 τ a shrPool0 tkFn opaqueSpec
                           else iprop(emp))
                        else iprop(emp)
                    let wires : DagWirePreds T GF Eff pc hvalid.ctx :=
                      { mainInWire := wireFn
                        pipeOutWire := wireFn
                        nestedInTicket := tkFn }
                    iunfold Φ_p
                    iunfold aeneasMode2FnSpec
                    iunfold aeneasSigFnSpec
                    dsimp only
                    iexists res_val, ({} : CallBindCursor T GF Eff pc), wires
                    isplitl [Hψ_it]; · iexact Hψ_it
                    isplitl [Hpool_u']; · iexact Hpool_u'
                    rw [show res_val = cast (by simp [hmut_true])
                        ((cast (by rw [hsig_out, PolyTyCtx.carrier_unit]) () : hvalid.ctx.carrier info.sig.output), bk_raw) from rfl,
                      ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
                    isplitr [Hpts_x' Hpts_y' Hown_x2' Hown_y2']
                    · have hres_u : hvalid.env.resolve? .unit = some (unitHiTyRel pc) := by
                        dsimp only [HiTypeEnv.resolve?]; exact resolveSymHiTyRel?_unit hvalid.env
                      iapply (mem_ownCallRet_borrowFree hvalid.env hvalid.ctx hvalid.bridge opaqueSpec {} γt _ rv
                        .unit hsig_out hb_unit hres_u (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) ()
                        ((hvalid.bridge.rel_unit hres_u _ ()).mpr trivial))
                      iapply (unitHiTyRel_hiOwnVal_iff pc γt () rv).mpr
                      ipureintro; exact hrv
                    isplitl [Hpts_x' Hpts_y' Hown_x2' Hown_y2']
                    · unfold BackTupleSpec
                      rw [backTupleSpecAux_triple_01_2 _ _ _ _ _ _ _ _ _ _ _ hdag_eq hno_ni0 hno_ni1 hyes_ni2]
                      have h_bk_tup :
                          BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap =
                          (BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (mainInSlotTysAt info ρ₀) (mainOutSlotTysAt info ρ₀) hvalid.ctx.adtMap ×
                           BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (mainInSlotTysAt info ρ₁) (mainOutSlotTysAt info ρ₁) hvalid.ctx.adtMap ×
                           (BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (pipeInSlotTysAt info ρ₂) (pipeOutSlotTysAt info ρ₂) hvalid.ctx.adtMap ×
                            BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (mainInSlotTysAt info ρ₂) (mainOutSlotTysAt info ρ₂) hvalid.ctx.adtMap)) := by
                        dsimp only [BackClosureTuple]
                        rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                        simp only [hno_ni0, hno_ni1, hyes_ni2, Bool.false_eq_true, ↓reduceIte]
                      have h_c0 :
                          (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) A_u) =
                          BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                            (mainInSlotTysAt info ρ₀) (mainOutSlotTysAt info ρ₀) hvalid.ctx.adtMap := by
                        dsimp only [BackSlotClosure]; rw [hmi0, hmo0]; dsimp only [List.map, rightProdType]; rw [h_adt_er]
                      have h_c1 :
                          (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) A_u) =
                          BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                            (mainInSlotTysAt info ρ₁) (mainOutSlotTysAt info ρ₁) hvalid.ctx.adtMap := by
                        dsimp only [BackSlotClosure]; rw [hmi1, hmo1]; dsimp only [List.map, rightProdType]; rw [h_adt_er]
                      have h_c2 :
                          (((A_u × A_u) → _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u)) ×
                           ((A_u × A_u) → _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u))) =
                          (BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (pipeInSlotTysAt info ρ₂) (pipeOutSlotTysAt info ρ₂) hvalid.ctx.adtMap ×
                           BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (mainInSlotTysAt info ρ₂) (mainOutSlotTysAt info ρ₂) hvalid.ctx.adtMap) := by
                        dsimp only [BackSlotClosure]; rw [hpi2, hpo2, hmi2, hmo2]; dsimp only [List.map, rightProdType]; rw [h_adt_er]
                      have h_bk_proj :
                          cast h_bk_tup bk_raw =
                            (cast h_c0 (fun (_ : Unit) => (_root_.Pure.pure a_in_pair.2 : _root_.ITree.ITree (termE ⊕ₑ Eff) A_u)),
                             cast h_c1 (fun (_ : Unit) => (_root_.Pure.pure a_in_pair.1 : _root_.ITree.ITree (termE ⊕ₑ Eff) A_u)),
                             cast h_c2 ((fun (p : A_u × A_u) => (_root_.Pure.pure (p.2, p.1) : _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u))),
                                        (fun (p : A_u × A_u) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u))))) := by
                        dsimp only [bk_raw]; rw [cast_cast]
                        exact mem_cast_triple_01_2_proj (hbk_type.trans h_bk_tup) h_c0 h_c1 h_c2 _ _ _
                      have hc_swap := mem_cast_prod_compat
                        (B := hvalid.ctx.carrier (.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut))
                        (C := hvalid.ctx.carrier (.ref ρ₁ (.ref ρ₂ innerU .Mut) .Mut))
                        (D := hvalid.ctx.carrier innerU)
                        (E := hvalid.ctx.carrier innerU)
                        (by rw [hsig_in]; rfl)
                        (by rw [hsig_in]; simp [rightProdType, PolyTyCtx.carrier_ref])
                        ((hvalid.ctx.carrier_ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut).trans
                          (hvalid.ctx.carrier_ref ρ₂ innerU .Mut))
                        ((hvalid.ctx.carrier_ref ρ₁ (.ref ρ₂ innerU .Mut) .Mut).trans
                          (hvalid.ctx.carrier_ref ρ₂ innerU .Mut))
                        binds.a_args
                      have hrel_y2_u : hvalid.bridge.rel innerU H_U hres_U a_in_pair.2 a_hi_y2 := by
                        have heq2 : cast (hvalid.ctx.carrier_ref ρ₂ innerU .Mut)
                            (cast (hvalid.ctx.carrier_ref ρ₁ (.ref ρ₂ innerU .Mut) .Mut)
                              (cast (by rw [hsig_in]; rfl :
                                rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
                                  (hvalid.ctx.carrier (.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut) ×
                                   hvalid.ctx.carrier (.ref ρ₁ (.ref ρ₂ innerU .Mut) .Mut))) binds.a_args).2) =
                            a_in_pair.2 := by
                          rw [cast_cast]; exact hc_swap.2
                        rwa [← heq2]
                      have hrel_x2_u : hvalid.bridge.rel innerU H_U hres_U a_in_pair.1 a_hi_x2 := by
                        have heq1 : cast (hvalid.ctx.carrier_ref ρ₂ innerU .Mut)
                            (cast (hvalid.ctx.carrier_ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut)
                              (cast (by rw [hsig_in]; rfl :
                                rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
                                  (hvalid.ctx.carrier (.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut) ×
                                   hvalid.ctx.carrier (.ref ρ₁ (.ref ρ₂ innerU .Mut) .Mut))) binds.a_args).1) =
                            a_in_pair.1 := by
                          rw [cast_cast]; exact hc_swap.1
                        rwa [← heq1]
                      have h_er_carrier : hvalid.ctx.carrier innerU.eraseSlotTy = A_u := h_adt_er
                      have h_pipe_in_ty : (A_u × A_u) = rightProdType ((pipeInSlotTysAt info ρ₂).map hvalid.ctx.carrier) := by
                        rw [hpi2]; dsimp only [List.map, rightProdType]; rw [h_er_carrier]
                      have h_pipe_out_ty : (A_u × A_u) = rightProdType ((pipeOutSlotTysAt info ρ₂).map hvalid.ctx.carrier) := by
                        rw [hpo2]; dsimp only [List.map, rightProdType]; rw [h_er_carrier]
                      have h_main_in_ty : (A_u × A_u) = rightProdType ((mainInSlotTysAt info ρ₂).map hvalid.ctx.carrier) := by
                        rw [hmi2]; dsimp only [List.map, rightProdType]; rw [h_er_carrier]
                      have h_main_out_ty : (A_u × A_u) = rightProdType ((mainOutSlotTysAt info ρ₂).map hvalid.ctx.carrier) := by
                        rw [hmo2]; dsimp only [List.map, rightProdType]; rw [h_er_carrier]
                      have hnoReg_all := (SymTy.hasNoRegions_iff_allRegions_nil innerU).mp hnoRegU
                      have hsh_ref : (SymTy.ref ρ₂ innerU .Mut).nestedMutShapeOk = true := by
                        rw [SymTy.nestedMutShapeOk.eq_def]; exact SymTy.hasBorrows_false_imp_nestedMutShapeOk innerU hbU
                      have hcon_ref : (SymTy.ref ρ₂ innerU .Mut).containsRegion ρ₂ = true := by
                        simp [SymTy.containsRegion, SymTy.allRegions, hnoReg_all]
                      have hc1 : (ρ₂ != .erased && ρ₀ != .erased && ρ₀ != ρ₂ &&
                          (SymTy.ref ρ₂ innerU .Mut).hasBorrows && (SymTy.ref ρ₂ innerU .Mut).nestedMutShapeOk &&
                          (SymTy.ref ρ₂ innerU .Mut).containsRegion ρ₂) = true := by
                        simp [hne₀, hne₂, hdiff₀₂, hbor_ref, hsh_ref, hcon_ref]
                      have hc2 : (ρ₂ != .erased && ρ₁ != .erased && ρ₁ != ρ₂ &&
                          (SymTy.ref ρ₂ innerU .Mut).hasBorrows && (SymTy.ref ρ₂ innerU .Mut).nestedMutShapeOk &&
                          (SymTy.ref ρ₂ innerU .Mut).containsRegion ρ₂) = true := by
                        simp [hne₁, hne₂, hdiff₁₂, hbor_ref, hsh_ref, hcon_ref]
                      have hn_in2_len : (info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ₂)).length = 2 := by
                        have hgb_ref : (SymTy.ref ρ₂ innerU .Mut).giveBackSlotTy? [ρ₂] = some innerU.eraseSlotTy := by
                          rw [SymTy.giveBackSlotTy?.eq_def]; dsimp only; simp
                        rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                        rw [SymTy.nestedMutInnerSlotsAt.eq_def, SymTy.nestedMutInnerSlotsAt.eq_def]
                        dsimp only; simp only [hc1, hc2, ↓reduceIte, hgb_ref]; rfl
                      have hn_in2_orig : info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ₂) =
                          [.ref ρ₂ innerU .Mut, .ref ρ₂ innerU .Mut] := by
                        have hgb_orig : (SymTy.ref ρ₂ innerU .Mut).giveBackOrigProjTy? [ρ₂] = some (.ref ρ₂ innerU .Mut) := by
                          rw [SymTy.giveBackOrigProjTy?.eq_def]; simp
                        rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                        rw [SymTy.nestedMutOrigInnerTysAt.eq_def, SymTy.nestedMutOrigInnerTysAt.eq_def]
                        dsimp only; simp only [hc1, hc2, ↓reduceIte, hgb_orig]; rfl
                      have hn_out2_len : (info.sig.output.nestedMutInnerSlotsAt ρ₂).length = 0 := by
                        rw [hsig_out, SymTy.nestedMutInnerSlotsAt.eq_def]; rfl
                      have hn_out2_orig : info.sig.output.nestedMutOrigInnerTysAt ρ₂ = [] := by
                        rw [hsig_out, SymTy.nestedMutOrigInnerTysAt.eq_def]; rfl
                      isplitl [Hpts_x' Hown_y2']
                      · unfold MainBackClosureSpec
                        iintro %TermPost' %a_in %Ψ_back Hpool_b _ Hwp_back
                        let a_out0 : rightProdType ((mainOutSlotTysAt info ρ₀).map hvalid.ctx.carrier) :=
                          cast (by rw [hmo0]; simp [rightProdType]; exact h_adt_er.symm) a_in_pair.2
                        have hcl_eq : (cast h_bk_tup bk_raw).1 a_in = _root_.Pure.pure a_out0 := by
                          rw [h_bk_proj]
                          exact mem_cast_closure1_app h_c0 rfl (by rw [hmi0]; rfl)
                            (by rw [hmo0]; simp [rightProdType]; exact h_adt_er.symm) a_in_pair.2 a_in
                        irevert Hwp_back; rw [hcl_eq, wpWith_pure]; iintro Hwp_back
                        imod Hwp_back with Hψ_back; imodintro
                        iexists a_out0
                        isplitl [Hpool_b]; · iexact Hpool_b
                        isplitr [Hψ_back]
                        · have hunp0 : unpackRightProd hvalid.ctx (mainOutSlotTysAt info ρ₀) a_out0 =
                              [⟨innerU.eraseSlotTy, cast h_adt_er.symm a_in_pair.2⟩] := by
                            dsimp only [a_out0]
                            have h := mem_unpackRightProd_singleton_cast hvalid.ctx hmo0 (cast h_adt_er.symm a_in_pair.2)
                            rwa [cast_cast] at h
                          rw [hmut0_eq, hproj_nil ρ₀, hnest_nil ρ₀ (Or.inl rfl), hnest_proj_nil ρ₀, hunp0]
                          have hd1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ₀)).length = 1 := by
                            rw [hsig_in]; simp [SymTy.directMutSlotTysAt.eq_def, hdiff₀₁.symm]
                          have hp0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ₀)).length = 0 := by
                            rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                            rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp
                          have hn0 : (if info.sig.nestedInnerRegions.contains ρ₀ then
                              info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ₀) else []).length = 0 := by
                            rw [hno_ni0]; rfl
                          have hno0_orig : (if info.sig.nestedInnerRegions.contains ρ₀ then
                              info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ₀) else []) = [] := by
                            rw [hno_ni0]; rfl
                          iapply (ownMainSlotTuple_direct_singleton_mpr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                            γt ρ₀ _ _ _ _ _ hd1 hp0 hn0 (mem_projMutOrigAdtTysAt_flatMap_nil hp0) hno0_orig
                            b_x innerU.eraseSlotTy (cast h_adt_er.symm a_in_pair.2)
                            (wires.mainOutWire ρ₀) shrPool0 wires.nestedInTicket)
                          iapply (ownMutBindPlace_restore_mutRef_outer hvalid.env hvalid.ctx hvalid.bridge γt b_x ρ₂ innerU
                            hne₂ hbU hres_U hb_x_in hty_in0_eq hal_x h_adt_er a_in_pair.2
                            b_y2.place hal_y2 v_y2' a_hi_y2 hrel_y2_u shrPool0 wires.nestedInTicket opaqueSpec)
                          isplitr; · iexact Haddr_x
                          isplitl [Hpts_x']; · iexact Hpts_x'
                          isplitr [Hown_y2']; · rw [hty_in0_eq]; iexact Hinb_x
                          isplitl [Hown_y2']; · iexact Hown_y2'
                          isplitr; · iexact Hinb_y2
                          dsimp only [wires, tkFn]
                          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
                          ipureintro; trivial
                        · iexact Hψ_back
                      isplitl [Hpts_y' Hown_x2']
                      · unfold MainBackClosureSpec
                        iintro %TermPost' %a_in %Ψ_back Hpool_b _ Hwp_back
                        let a_out1 : rightProdType ((mainOutSlotTysAt info ρ₁).map hvalid.ctx.carrier) :=
                          cast (by rw [hmo1]; simp [rightProdType]; exact h_adt_er.symm) a_in_pair.1
                        have hcl_eq : (cast h_bk_tup bk_raw).2.1 a_in = _root_.Pure.pure a_out1 := by
                          rw [h_bk_proj]
                          exact mem_cast_closure1_app h_c1 rfl (by rw [hmi1]; rfl)
                            (by rw [hmo1]; simp [rightProdType]; exact h_adt_er.symm) a_in_pair.1 a_in
                        irevert Hwp_back; rw [hcl_eq, wpWith_pure]; iintro Hwp_back
                        imod Hwp_back with Hψ_back; imodintro
                        iexists a_out1
                        isplitl [Hpool_b]; · iexact Hpool_b
                        isplitr [Hψ_back]
                        · have hunp1 : unpackRightProd hvalid.ctx (mainOutSlotTysAt info ρ₁) a_out1 =
                              [⟨innerU.eraseSlotTy, cast h_adt_er.symm a_in_pair.1⟩] := by
                            dsimp only [a_out1]
                            have h := mem_unpackRightProd_singleton_cast hvalid.ctx hmo1 (cast h_adt_er.symm a_in_pair.1)
                            rwa [cast_cast] at h
                          rw [hmut1_eq, hproj_nil ρ₁, hnest_nil ρ₁ (Or.inr rfl), hnest_proj_nil ρ₁, hunp1]
                          have hd1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ₁)).length = 1 := by
                            rw [hsig_in]; simp [SymTy.directMutSlotTysAt.eq_def, hdiff₀₁]
                          have hp0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ₁)).length = 0 := by
                            rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                            rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp
                          have hn0 : (if info.sig.nestedInnerRegions.contains ρ₁ then
                              info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ₁) else []).length = 0 := by
                            rw [hno_ni1]; rfl
                          have hno1_orig : (if info.sig.nestedInnerRegions.contains ρ₁ then
                              info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ₁) else []) = [] := by
                            rw [hno_ni1]; rfl
                          iapply (ownMainSlotTuple_direct_singleton_mpr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                            γt ρ₁ _ _ _ _ _ hd1 hp0 hn0 (mem_projMutOrigAdtTysAt_flatMap_nil hp0) hno1_orig
                            b_y innerU.eraseSlotTy (cast h_adt_er.symm a_in_pair.1)
                            (wires.mainOutWire ρ₁) shrPool0 wires.nestedInTicket)
                          iapply (ownMutBindPlace_restore_mutRef_outer hvalid.env hvalid.ctx hvalid.bridge γt b_y ρ₂ innerU
                            hne₂ hbU hres_U hb_y_in hty_in1_eq hal_y h_adt_er a_in_pair.1
                            b_x2.place hal_x2 v_x2' a_hi_x2 hrel_x2_u shrPool0 wires.nestedInTicket opaqueSpec)
                          isplitr; · iexact Haddr_y
                          isplitl [Hpts_y']; · iexact Hpts_y'
                          isplitr [Hown_x2']; · rw [hty_in1_eq]; iexact Hinb_y
                          isplitl [Hown_x2']; · iexact Hown_x2'
                          isplitr; · iexact Hinb_x2
                          dsimp only [wires, tkFn]
                          simp only [beq_self_eq_true, Bool.and_self, beq_false_of_ne hloan_ne.symm, Bool.false_eq_true, ↓reduceIte]
                          ipureintro; trivial
                        · iexact Hψ_back
                      isplitr
                      · unfold PipeBackClosureSpec
                        iintro %TermPost' %a_in %Ψ_pipe Hpool_b Hpipe_in _ Hwp_pipe
                        let p_in : A_u × A_u := cast h_pipe_in_ty.symm a_in
                        have hunp_in : unpackRightProd hvalid.ctx (pipeInSlotTysAt info ρ₂) a_in =
                            [⟨innerU.eraseSlotTy, cast h_adt_er.symm p_in.1⟩,
                             ⟨innerU.eraseSlotTy, cast h_adt_er.symm p_in.2⟩] := by
                          have h := mem_unpackRightProd_pair_cast hvalid.ctx hpi2 h_adt_er.symm h_pipe_in_ty p_in
                          rw [cast_cast] at h; exact h
                        have hloans_eq := collectOuterMutLoans_memSwapMutRef hvalid.ctx opaqueSpec γt binds
                          hsig_in hne₀ hne₁ hne₂ hdiff₀₂ hdiff₁₂ hbU hnoRegU hpop0 hstep1 hpop1
                        have her_ref : innerU.eraseSlotTy.eraseSlotTy = (SymTy.ref ρ₂ innerU .Mut).eraseSlotTy := by
                          rw [SymTy.eraseSlotTy_idem]; symm; rw [SymTy.eraseSlotTy.eq_def]
                        irevert Hpipe_in
                        rw [hloans_eq, hnest_proj_nil ρ₂, hn_in2_len, hunp_in]
                        simp only [List.take_succ_cons, List.take_zero, OwnPipeInNestedSlots,
                          dite_eq_left her_ref, ownPipeNestedVal_ref_mut]
                        iintro ⟨Hleaf0, Hleaf1, _⟩
                        ihave Hb_y2 := (ownPipeLeafSlot_to_ownMutBindPlace hvalid.env hvalid.ctx hvalid.bridge γt
                          b_y2 innerU hbU hres_U hb_y2_er hb_y2_nb her_U _ (cast h_adt_er.symm p_in.1)
                          ((cast_heq _ _).trans (cast_heq _ _))
                          (wires.nestedInTicket ρ₂ b_x.loan 0)
                          (by
                            intro p; dsimp only [wires, tkFn]
                            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]; exact .rfl)
                          opaqueSpec shrPool0 wires.nestedInTicket b_x.loan tkFn) $$ [Hleaf0]
                        · isplitr; · iexact Haddr_y2
                          iexact Hleaf0
                        ihave Hb_x2 := (ownPipeLeafSlot_to_ownMutBindPlace hvalid.env hvalid.ctx hvalid.bridge γt
                          b_x2 innerU hbU hres_U hb_x2_er hb_x2_nb her_U _ (cast h_adt_er.symm p_in.2)
                          ((cast_heq _ _).trans (cast_heq _ _))
                          (wires.nestedInTicket ρ₂ b_y.loan 0)
                          (by
                            intro p; dsimp only [wires, tkFn]
                            simp only [beq_self_eq_true, Bool.and_self, beq_false_of_ne hloan_ne.symm, ↓reduceIte]
                            exact .rfl)
                          opaqueSpec shrPool0 wires.nestedInTicket b_y.loan tkFn) $$ [Hleaf1]
                        · isplitr; · iexact Haddr_x2
                          iexact Hleaf1
                        let a_out_p : rightProdType ((pipeOutSlotTysAt info ρ₂).map hvalid.ctx.carrier) :=
                          cast h_pipe_out_ty (p_in.2, p_in.1)
                        have hcl_eq : (cast h_bk_tup bk_raw).2.2.1 a_in = _root_.Pure.pure a_out_p := by
                          rw [h_bk_proj]
                          exact mem_cast_swap_id_app_1 h_c2 rfl h_pipe_in_ty h_pipe_out_ty h_main_in_ty h_main_out_ty a_in
                        irevert Hwp_pipe; rw [hcl_eq, wpWith_pure]; iintro Hwp_pipe
                        imod Hwp_pipe with Hψ_pipe; imodintro
                        have hunp_out : unpackRightProd hvalid.ctx (pipeOutSlotTysAt info ρ₂) a_out_p =
                            [⟨innerU.eraseSlotTy, cast h_adt_er.symm p_in.2⟩,
                             ⟨innerU.eraseSlotTy, cast h_adt_er.symm p_in.1⟩] :=
                          mem_unpackRightProd_pair_cast hvalid.ctx hpo2 h_adt_er.symm h_pipe_out_ty (p_in.2, p_in.1)
                        iexists a_out_p
                        isplitl [Hpool_b]; · iexact Hpool_b
                        isplitr [Hb_x2 Hb_y2 Hψ_pipe]
                        · rw [hn_out2_orig, hn_out2_len, hunp_out, List.take_zero]
                          simp only [OwnPipeOutNestedSlots]; itrivial
                        isplitl [Hb_x2 Hb_y2]
                        · rw [hn_out2_len, hunp_out, List.drop_zero]
                          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
                          isplitl [Hb_x2]
                          · dsimp only [wires, wireFn]; simp only [beq_self_eq_true, ↓reduceIte]; iexact Hb_x2
                          · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                            dsimp only [wires, wireFn]; simp; iexact Hb_y2
                        · iexact Hψ_pipe
                      · unfold MainBackClosureSpec
                        iintro %TermPost' %a_in %Ψ_back Hpool_b Hmain_in Hwp_back
                        let p_in : A_u × A_u := cast h_main_in_ty.symm a_in
                        have hunp_in : unpackRightProd hvalid.ctx (mainInSlotTysAt info ρ₂) a_in =
                            [⟨innerU.eraseSlotTy, cast h_adt_er.symm p_in.1⟩,
                             ⟨innerU.eraseSlotTy, cast h_adt_er.symm p_in.2⟩] := by
                          have h := mem_unpackRightProd_pair_cast hvalid.ctx hmi2 h_adt_er.symm h_main_in_ty p_in
                          rw [cast_cast] at h; exact h
                        have hd0_in : (info.sig.output.directMutSlotTysAt ρ₂).length = 0 := by
                          rw [hsig_out, SymTy.directMutSlotTysAt.eq_def]; rfl
                        have hp0_in : (info.sig.output.projMutSlotTysAt ρ₂).length = 0 := by
                          rw [hsig_out, SymTy.projMutSlotTysAt.eq_def]; rfl
                        have hn0_in : (if info.sig.nestedInnerRegions.contains ρ₂ then
                            info.sig.output.nestedMutInnerSlotsAt ρ₂ else []).length = 0 := by
                          simp only [hyes_ni2, ↓reduceIte, hn_out2_len]
                        irevert Hmain_in; unfold OwnMainSlotTuple
                        rw [hd0_in, hp0_in, hn0_in, hunp_in]
                        dsimp only
                        rw [List.drop_zero, List.drop_zero, List.drop_zero,
                          BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_singleton.to_eq]
                        iintro ⟨_, _, _, Hb0, Hb1⟩
                        let a_out_m : rightProdType ((mainOutSlotTysAt info ρ₂).map hvalid.ctx.carrier) :=
                          cast h_main_out_ty p_in
                        have hcl_eq : (cast h_bk_tup bk_raw).2.2.2 a_in = _root_.Pure.pure a_out_m := by
                          rw [h_bk_proj]
                          exact mem_cast_swap_id_app_2 h_c2 rfl h_pipe_in_ty h_pipe_out_ty h_main_in_ty h_main_out_ty a_in
                        irevert Hwp_back; rw [hcl_eq, wpWith_pure]; iintro Hwp_back
                        imod Hwp_back with Hψ_back; imodintro
                        iexists a_out_m
                        isplitl [Hpool_b]; · iexact Hpool_b
                        isplitr [Hψ_back]
                        · have hd0_out : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ₂)).length = 0 := by
                            rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                            rw [SymTy.directMutSlotTysAt.eq_def, SymTy.directMutSlotTysAt.eq_def]
                            simp [beq_false_of_ne hdiff₀₂, beq_false_of_ne hdiff₁₂]
                          have hp0_out : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ₂)).length = 0 := by
                            rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                            rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp
                          have hn2_out : (if info.sig.nestedInnerRegions.contains ρ₂ then
                              info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ₂) else []).length = 2 := by
                            simp only [hyes_ni2, ↓reduceIte, hn_in2_len]
                          have hno2_orig : (if info.sig.nestedInnerRegions.contains ρ₂ then
                              info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ₂) else []) =
                              [.ref ρ₂ innerU .Mut, .ref ρ₂ innerU .Mut] := by
                            simp only [hyes_ni2, ↓reduceIte, hn_in2_orig]
                          have hunp_out : unpackRightProd hvalid.ctx (mainOutSlotTysAt info ρ₂) a_out_m =
                              [⟨innerU.eraseSlotTy, cast h_adt_er.symm p_in.1⟩,
                               ⟨innerU.eraseSlotTy, cast h_adt_er.symm p_in.2⟩] :=
                            mem_unpackRightProd_pair_cast hvalid.ctx hmo2 h_adt_er.symm h_main_out_ty p_in
                          have her_ref : innerU.eraseSlotTy.eraseSlotTy = (SymTy.ref ρ₂ innerU .Mut).eraseSlotTy := by
                            rw [SymTy.eraseSlotTy_idem]; symm; rw [SymTy.eraseSlotTy.eq_def]
                          rw [hmut2_eq, hproj_nil ρ₂, hnest2_eq, hnest_proj_nil ρ₂,
                              hd0_out, hp0_out, hn2_out,
                              mem_projMutOrigAdtTysAt_flatMap_nil hp0_out, hno2_orig, hunp_out]
                          simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
                            OwnMutBindSlotsExact, OwnProjAdtSlotsExact, OwnNestedMutSlotsExact,
                            dite_eq_left her_ref, ownNestedMutVal_ref_mut]
                          isplitr; · itrivial
                          isplitr; · itrivial
                          isplitl [Hb0 Hb1]
                          · isplitl [Hb0]
                            · irevert Hb0; dsimp only [wires, wireFn, shrPool0]
                              simp only [beq_self_eq_true, ↓reduceIte]
                              rw [ownMutBindPlace_congr_eraseSlotTy hvalid.env hvalid.ctx hvalid.bridge γt b_x2
                                ((SymTy.eraseSlotTy_idem innerU).trans hb_x2_er.symm) hb_x2_er.symm
                                _ _ ((cast_heq _ _).trans (cast_heq _ _)).symm]
                              iintro Hb0; iexact Hb0
                            isplitl [Hb1]
                            · have h10 : ((1 : Nat) == 0) = false := rfl
                              irevert Hb1; dsimp only [wires, wireFn, shrPool0]
                              simp only [beq_self_eq_true, h10, Bool.false_eq_true, ↓reduceIte]
                              rw [ownMutBindPlace_congr_eraseSlotTy hvalid.env hvalid.ctx hvalid.bridge γt b_y2
                                ((SymTy.eraseSlotTy_idem innerU).trans hb_y2_er.symm) hb_y2_er.symm
                                _ _ ((cast_heq _ _).trans (cast_heq _ _)).symm]
                              iintro Hb1; iexact Hb1
                            itrivial
                          · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                        · iexact Hψ_back
                    · iapply (ShrReturnWands_of_noCompound binds {} γt (fun r _ => hcomp_nil r))
                      rw [hact_eq]
                      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
                      isplitr
                      · iintro _; rw [hshr_nil ρ₀]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
                        isplitr
                        · iintro _; rw [hshr_nil ρ₁]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                        · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                          iintro _; rw [hshr_nil ρ₂]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                  · rw [wpWith_pure]; imodintro; iexact Hψ_it

/-- Canonical `CrateMode2FnEntry` builder for `core::mem::swap<&'2 mut U>`. -/
noncomputable def mkMemSwapMutRefMode2Entry {krate : Crate}
    (polyFunId : FunDeclId) (fd_poly fd_inst : FunDecl)
    (adtMap : AdtCarrierMap) (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar))
    (fnName : FnName) (ρ₀ ρ₁ ρ₂ : RegionVar) (innerU : SymTy)
    (hreg_nr : 2 ≤ gs.numRegions) (hty_nt : 1 ≤ gs.numTypes)
    (hreg₀ : gs.regSubst 0 = ρ₀) (hreg₁ : gs.regSubst 1 = ρ₁)
    (hty₀ : gs.tySubst 0 = .ref ρ₂ innerU .Mut)
    (hne₀ : ρ₀ ≠ .erased) (hne₁ : ρ₁ ≠ .erased) (hne₂ : ρ₂ ≠ .erased)
    (hdiff₀₁ : ρ₀ ≠ ρ₁) (hdiff₀₂ : ρ₀ ≠ ρ₂) (hdiff₁₂ : ρ₁ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true)
    (aliasFuel : Nat := 64) (l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel := {}) :
    CrateMode2FnEntry Eff krate where
  polyFunId      := polyFunId
  fd_poly        := fd_poly
  fd_inst        := fd_inst
  adtMap         := adtMap
  aliasFuel      := aliasFuel
  l1Env          := l1Env
  sig_poly       := memSwapPolySig
  gs             := gs
  callerOutlives := callerOutlives
  fnName         := fnName
  fModel         := memSwapMutRefITree fd_poly fd_inst adtMap gs callerOutlives ρ₀ ρ₁ ρ₂ innerU
    hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU

/-- Soundness proof discharging `CrateFnSpecsCharon_loeb`'s `mode2Fns` obligation
    (`OwnStateSpecs.aeneasMode2FnSpec`) verbatim for `mkMemSwapMutRefMode2Entry`. -/
theorem mkMemSwapMutRefMode2Entry_sound {krate : Crate}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (polyFunId : FunDeclId) (fd_poly fd_inst : FunDecl)
    (adtMap : AdtCarrierMap) (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar))
    (fnName : FnName) (ρ₀ ρ₁ ρ₂ : RegionVar) (innerU : SymTy)
    (hreg_nr : 2 ≤ gs.numRegions) (hty_nt : 1 ≤ gs.numTypes)
    (hreg₀ : gs.regSubst 0 = ρ₀) (hreg₁ : gs.regSubst 1 = ρ₁)
    (hty₀ : gs.tySubst 0 = .ref ρ₂ innerU .Mut)
    (hne₀ : ρ₀ ≠ .erased) (hne₁ : ρ₁ ≠ .erased) (hne₂ : ρ₂ ≠ .erased)
    (hdiff₀₁ : ρ₀ ≠ ρ₁) (hdiff₀₂ : ρ₀ ≠ ρ₂) (hdiff₁₂ : ρ₁ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true)
    (aliasFuel : Nat := 64) (l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel := {})
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (mfn : Function) (H_U H_T : HiTyRel T GF Eff pc)
          (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (p_x p_y : MrPlace) (a_x a_y : H_T.HiTy) (v_x v_y : LLBCVal)
          (Ψ : Unit × H_T.HiTy × H_T.HiTy → IProp GF),
          ⌜pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? innerU = some H_U ∧
            H_T.semInterp.resolvedTy.ty = .Ptr (.Ref .Mutable H_U.semInterp.resolvedTy.pointee) ∧
            H_T.semInterp.resolvedTy.pointee = (safeRefResolvedTy T .Mutable H_U.semInterp.resolvedTy.pointee).pointee⌝ -∗
          lfn_wp pc TermPost mfn (memSwapLFnSpec MSpecs TermPost H_T hsized p_x p_y a_x a_y v_x v_y Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (_hadt : hvalid.ctx.adtMap = adtMap) (mfn : Function),
        pc.env.prog.functions.get fnName = some mfn →
        ∃ (H_U : HiTyRel T GF Eff pc) (a0 a1 : LocalName),
          H_U.semInterp.resolvedTy.pointee.layout.isSized = true ∧
          hvalid.env.resolve? innerU = some H_U ∧
          MemSwapMutRefEraseCompat hvalid.env hvalid.ctx hvalid.bridge innerU H_U ∧
          mfn.args = [a0, a1]) :
    let e := mkMemSwapMutRefMode2Entry (Eff := Eff) polyFunId fd_poly fd_inst adtMap gs callerOutlives
      fnName ρ₀ ρ₁ ρ₂ innerU hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂
      hbU hnoRegU aliasFuel l1Env
    sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate e.fd_inst e.adtMap e.aliasFuel e.l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = e.adtMap) (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
          (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives)),
        ⌜pc.env.prog.functions.get e.fnName = some mfn⌝ -∗
        lfn_wp pc TermPost mfn
          (aeneasMode2FnSpec MSpecs TermPost hvalid e.sig_poly e.gs e.fd_poly.generics.numTraitClauses
            e.callerOutlives (e.evalWith pc hvalid hadt) binds fnEnv.opaqueSpec) := by
  intro e
  dsimp only [e, mkMemSwapMutRefMode2Entry, CrateMode2FnEntry.evalWith]
  iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %mfn %binds %hfn
  obtain ⟨H_U, a0, a1, hsized_U, hres_U, her_U, hargs_fn⟩ := hResolved hvalid hinst hadt mfn hfn
  iapply (memSwap_mutRef_mode2FnSpec_of_core MSpecs TermPost hvalid hadt gs callerOutlives
    ρ₀ ρ₁ ρ₂ innerU H_U hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂
    hbU hnoRegU hres_U her_U hsized_U binds mfn ⟨a0, a1, hargs_fn⟩ fnEnv.opaqueSpec)
  iintro %H_T %hsized %p_x %p_y %a_x %a_y %v_x %v_y %Ψ ⟨%hH_ty, %hH_pt⟩
  ihave Hc := hCore $$ [Hsglob Hspecs]
  · isplitr; · iexact Hsglob
    iexact Hspecs
  iapply Hc $$ %hvalid %hinst %mfn %H_U %H_T %hsized %p_x %p_y %a_x %a_y %v_x %v_y %Ψ []
  ipureintro; exact ⟨hfn, hres_U, hH_ty, hH_pt⟩

alias mkMemSwapMutRefMode2Entry_sound_indexed := mkMemSwapMutRefMode2Entry_sound

end MemSwapMutRefMode2

end Aeneas.Stdlib
