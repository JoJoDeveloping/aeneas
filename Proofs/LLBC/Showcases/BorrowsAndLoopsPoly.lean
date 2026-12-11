import Proofs.LLBC.Showcases.BorrowsAndLoopsSwap

/-!
# Showcase: Structured LLBC AST Verification of `borrows.llbc` — Part 1b (Polymorphic `swap_pair_by_val<T>`)

Companion module to `BorrowsAndLoopsSwap.lean` verifying polymorphic
`swap_pair_by_val<T>(p: Pair<T>) -> Pair<T>` (`fd 1`, `swapPairByVal_lfn_spec`) 100% on the
structured LLBC AST (`LAstWP`), parameterized over an arbitrary `(o : LayoutOracle)` and
`pc.env.prog` for any sized, `Freeze`, `hasNoSafePtrs` semantic type `I`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases.BorrowsAndLoops

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt

/-! ## Section 3b: Polymorphic `Pair<T>` Semantic Ownership & `swap_pair_by_val<T>` (`fd 1`) -/

section SwapPairByVal

private theorem borrows_getPolyTy0 (o : LayoutOracle) :
    getPolyTy? { borrowsBundle with oracle := o } 0 = .ok (.TypeVar 0 0) := rfl

private theorem borrows_fresh_getPolyTy0 (o : LayoutOracle) :
    getPolyTy? ({ borrowsBundle with oracle := o } : PolyBundle).withFreshClosures 0 = .ok (.TypeVar 0 0) := by
  unfold getPolyTy?; simp [PolyBundle.withFreshClosures]; rfl

private theorem resolvePoly?_borrows_var0_fresh_elim {b : PolyBundle}
    {env : MonoEnv} {r0 : ResolvedTy} {rest : List ResolvedTy} {r : ResolvedTy}
    (hgp : getPolyTy? b 0 = .ok (.TypeVar 0 0))
    (hty : env.tyArgs = r0 :: rest)
    (h : MiniRust.Poly.resolvePoly? X86_64 b env 0 false 64 = .ok r) :
    r.ty = r0.ty ∧ r.pointee = r0.pointee := by
  unfold MiniRust.Poly.resolvePoly? at h
  rw [hgp] at h
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at h
  rw [hty] at h
  have hget : (r0 :: rest)[0]? = some r0 := rfl
  rw [hget] at h
  dsimp only at h
  cases hpo : r0.isPointeeOnly <;> simp [hpo, throw, throwThe, MonadExceptOf.throw] at h
  cases h; exact ⟨rfl, rfl⟩


private def borrowsPairAdtDecl : PolyAdtDecl :=
  borrowsBundle.adts[1]'(by decide)

private theorem borrows_adt1_find (o : LayoutOracle) :
    findAdt? { borrowsBundle with oracle := o } 1 = .ok borrowsPairAdtDecl := rfl

private theorem borrows_adt1_fields : borrowsPairAdtDecl.kind = PolyAdtKind.Struct [0, 0] := rfl

private theorem borrows_adt1_notBox : borrowsPairAdtDecl.isBox = false := rfl

private theorem borrows_adt1_notUC : (borrowsPairAdtDecl.isUnsafeCell || borrowsPairAdtDecl.isUnsafePinned) = false := rfl

private theorem borrows_forIn_pair_fst {α β γ : Type}
    (f : α → Except String (β × γ)) :
    ∀ (xs : List α) (acc1 : List β) (acc2 : List γ),
      (do
        let (r1, _) ← forIn xs (acc1, acc2) fun x a => do
          let (y, z) ← f x
          return ForInStep.yield (a.1 ++ [y], a.2 ++ [z])
        Pure.pure r1) =
      (do let ys ← xs.mapM (fun x => Prod.fst <$> f x); Pure.pure (acc1 ++ ys))
  | [], acc1, _ => by simp [List.mapM_nil]
  | x :: xs, acc1, acc2 => by
    simp only [List.forIn_cons, List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map]
    cases f x with
    | error _ => rfl
    | ok p =>
      rcases p with ⟨y, z⟩
      dsimp only
      have ih := borrows_forIn_pair_fst f xs (acc1 ++ [y]) (acc2 ++ [z])
      dsimp only [bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map] at ih
      rw [ih]
      generalize List.mapM (m := Except String) _ xs = res
      cases res <;> simp [List.append_assoc]

private theorem borrows_adt1_noPack : ∀ p, borrowsPairAdtDecl.repr.alignModif ≠ some (AlignmentModifier.Pack p) := by
  intro p h; cases h

theorem borrows_pair_struct_info {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    {id : PolyTyId} {trIds : List TraitRefId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt 1 [0] [] trIds))
    {I : SemTyInterp X86_64 GF pc} (hI0 : κ.tyArgs[0]? = some I)
    {rty0 rtyPair : ResolvedTy}
    (_hres0 : κ.resolvePoly? 0 false = .ok rty0)
    (hresP : κ.resolvePoly? id false = .ok rtyPair)
    {sz0 szP : Specr.Size} {al0 alP : Specr.Align}
    (hsz0 : I.resolvedTy.pointee.layout = .Sized sz0 al0)
    (hszP : rtyPair.pointee.layout = .Sized szP alP) :
    ∃ (off0 off1 : Offset) (head : TupleHeadLayout) (rTraits' : List ResolvedTraitRef),
      rtyPair.ty = .Tuple [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head none ∧
      rtyPair.ty.Wf X86_64 pc.env.prog ∧
      rtyPair.ty.layout? X86_64 = some (.Sized szP alP) ∧
      (I.resolvedTy.pointee.freeze = true → rtyPair.pointee.freeze = true) ∧
      (I.resolvedTy.ty.hasNoSafePtrs = true → rtyPair.ty.hasNoSafePtrs = true) ∧
      resolveConstsAndTraitsLocal X86_64 pc.bundle κ.monoEnv [] trIds 63 = .ok ([], rTraits') ∧
      (∀ (p : MrPlace), p.aligned = true → alP.isAligned p.ptr.thin_pointer.addr = true →
        tupleFieldsAligned X86_64 p [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] = true ∧
        ∀ f ∈ ([(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] : List (Offset × _root_.MiniRust.Ty)),
          ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) →
            fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) := by
  have hadt : findAdt? pc.bundle 1 = .ok borrowsPairAdtDecl := by rw [hbundle]; exact borrows_adt1_find o
  have hresP_eq : κ.resolvePoly? id false 64 = .ok rtyPair := hresP
  rcases InstCtx.resolvePoly?_struct_inv κ hgp hadt borrows_adt1_notBox borrows_adt1_fields hresP_eq with
    ⟨rTys, mConsts, rTraits, rFields, sizedFields, head, unsizedField,
      _, hmapF, htup, hwf, hlay, _, hun_none, _, halign, _, _, hfreeze, _, _, _, hcArgs, _,
      rCT, rCTr, htMap, _, hlenCT, htyCT, hptCT, _, _, htrMap, _⟩
  have hlay_sz : rtyPair.ty.layout? X86_64 = some (.Sized szP alP) := hlay.trans (congrArg some hszP)
  have hun : unsizedField = none := by
    cases unsizedField with
    | none => rfl
    | some uf =>
      rw [htup] at hlay_sz
      cases huf : _root_.MiniRust.Ty.layout? X86_64 uf <;>
        (change (match _root_.MiniRust.Ty.layout? X86_64 uf with | some val => some (LayoutStrategy.Tuple head val) | none => none) = some (LayoutStrategy.Sized szP alP) at hlay_sz;
         rw [huf] at hlay_sz; cases hlay_sz)
  obtain ⟨hlen_sf, hf_ty⟩ := hun_none hun
  subst hun
  have hsz_head : head.headSizeAndAlign = (szP, alP) := by
    rw [htup] at hlay_sz
    change some (LayoutStrategy.Sized head.headSizeAndAlign.1 head.headSizeAndAlign.2) = some (LayoutStrategy.Sized szP alP) at hlay_sz
    cases hlay_sz; rfl
  have hadt_byval : adtUsesTypeVarByValue pc.bundle borrowsPairAdtDecl 0 = true := by
    rw [hbundle]; rfl
  simp only [List.zipIdx_cons, Nat.zero_add, List.zipIdx_nil, List.mapM_cons, List.mapM_nil,
    hadt_byval, Bool.not_true, bind, Except.bind, Pure.pure, Except.pure] at htMap
  have hrc_ok : ∃ rc0, rCT = [rc0] ∧
      MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ.monoEnv 0 false 63
        (pc.bundle.hasPointeeOnly && adtUsesTypeVarByValue pc.bundle borrowsPairAdtDecl 0 (includeZeroArray := true)) true = .ok rc0 := by
    cases h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ.monoEnv 0 false 63
        (pc.bundle.hasPointeeOnly && adtUsesTypeVarByValue pc.bundle borrowsPairAdtDecl 0 (includeZeroArray := true)) true with
    | error e => rw [h0] at htMap; cases htMap
    | ok v =>
      rw [h0] at htMap; cases htMap; exact ⟨v, rfl, rfl⟩
  rcases hrc_ok with ⟨rc0, rfl, hrc0_res⟩
  have hgp0_fresh : getPolyTy? pc.bundle.withFreshClosures 0 = .ok (.TypeVar 0 0) := by
    rw [hbundle]; exact borrows_fresh_getPolyTy0 o
  have hgp0_plain : getPolyTy? pc.bundle 0 = .ok (.TypeVar 0 0) := by
    rw [hbundle]; exact borrows_getPolyTy0 o
  have hrc0_eq : rc0.ty = I.resolvedTy.ty ∧ rc0.pointee = I.resolvedTy.pointee := by
    unfold MiniRust.Poly.resolvePoly? at hrc0_res
    rw [hgp0_plain] at hrc0_res
    dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hrc0_res
    have hmap : κ.monoEnv.tyArgs[0]? = some I.resolvedTy := by dsimp only [InstCtx.monoEnv]; simp [hI0]
    rw [hmap] at hrc0_res; dsimp only at hrc0_res
    cases hpo : I.resolvedTy.isPointeeOnly <;> simp [hpo, throw, throwThe, MonadExceptOf.throw] at hrc0_res
    cases hrc0_res; exact ⟨rfl, rfl⟩
  rcases rTys with _ | ⟨rt0, _ | _⟩ <;> try (simp at hlenCT)
  have hrt0_ty : rt0.ty = I.resolvedTy.ty := by
    simp only [List.map_cons, List.cons.injEq] at htyCT
    exact htyCT.1.trans hrc0_eq.1
  have hrt0_pt : rt0.pointee = I.resolvedTy.pointee := by
    simp only [List.map_cons, List.cons.injEq] at hptCT
    exact hptCT.1.trans hrc0_eq.2
  simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, Pure.pure, Except.pure] at hmapF
  have hrf_ok : ∃ rf0, rFields = [rf0, rf0] ∧
      MiniRust.Poly.resolvePoly? X86_64 pc.bundle.withFreshClosures
        { tyArgs := [rt0], constArgs := mConsts, traitArgs := rTraits } 0 = .ok rf0 := by
    cases h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle.withFreshClosures
        { tyArgs := [rt0], constArgs := mConsts, traitArgs := rTraits } 0 with
    | error _ => rw [h0] at hmapF; cases hmapF
    | ok v =>
      rw [h0] at hmapF; dsimp only at hmapF; cases hmapF; exact ⟨v, rfl, rfl⟩
  rcases hrf_ok with ⟨rf0, rfl, hrf0_res⟩
  have hrf0_eq : rf0.ty = I.resolvedTy.ty ∧ rf0.pointee = I.resolvedTy.pointee := by
    have hr := resolvePoly?_borrows_var0_fresh_elim hgp0_fresh rfl hrf0_res
    exact ⟨hr.1.trans hrt0_ty, hr.2.trans hrt0_pt⟩
  have hrFields_len : ([rf0, rf0] : List ResolvedTy).length = 2 := rfl
  rw [hrFields_len] at hlen_sf
  rcases sizedFields with _ | ⟨⟨off0, fty0⟩, _ | ⟨⟨off1, fty1⟩, _ | _⟩⟩ <;> try (simp at hlen_sf)
  have hfty0 : fty0 = I.resolvedTy.ty :=
    Eq.trans (hf_ty 0 (by simp) (by simp)) hrf0_eq.1
  have hfty1 : fty1 = I.resolvedTy.ty :=
    Eq.trans (hf_ty 1 (by simp) (by simp)) hrf0_eq.1
  subst hfty0 hfty1
  have hmConsts_nil : mConsts = [] := by cases hcArgs; rfl
  have hct_ok : resolveConstsAndTraitsLocal X86_64 pc.bundle κ.monoEnv [] trIds 63 = .ok ([], rCTr) := by
    change resolveConstsAndTraits X86_64 pc.bundle κ.monoEnv [] trIds 63 = .ok ([], rCTr)
    unfold resolveConstsAndTraits
    have hfst := borrows_forIn_pair_fst
      (fun tr => resolveTraitRefWithParents? X86_64 pc.bundle κ.monoEnv tr 63) trIds [] []
    rw [htrMap] at hfst
    cases hfor : forIn trIds (([] : List ResolvedTraitRef), ([] : List TraitParentWitness)) (fun tr acc => do
      let (rtr, rps) ← resolveTraitRefWithParents? X86_64 pc.bundle κ.monoEnv tr 63
      return ForInStep.yield (acc.1 ++ [rtr], acc.2 ++ [rps])) with
    | error _ =>
      dsimp only [List.forIn_nil, bind, Except.bind, Pure.pure, Except.pure, List.nil_append] at hfor hfst
      rw [hfor] at hfst; cases hfst
    | ok pair =>
      dsimp only [List.forIn_nil, bind, Except.bind, Pure.pure, Except.pure, List.nil_append] at hfor hfst ⊢
      rw [hfor] at hfst; injection hfst with hp; rw [hp]
  have hlay0 : I.resolvedTy.ty.layout? X86_64 = some (.Sized sz0 al0) := I.tyWf.layout_eq.trans (congrArg some hsz0)
  refine ⟨off0, off1, head, rCTr, htup, hwf, hlay_sz, ?_, ?_, hct_ok, ?_⟩
  · intro hfr
    have := hfreeze borrows_adt1_notUC
    simp [this, hrf0_eq.2, hfr]
  · intro hno
    rw [htup]
    simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, hno]
  · intro p _ halP_addr
    have halign' := halign borrows_adt1_noPack
    have hhead_al : head.align = alP := by cases hsz_head; rfl
    have hal_fld : ∀ f ∈ ([(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] : List (Offset × _root_.MiniRust.Ty)),
        ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) →
          fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true := by
      intro f hf fsz fal hflay
      obtain ⟨hle, hdvd⟩ := halign' f.1 f.2 fsz fal hf hflay
      rw [hhead_al] at hle
      have hal_base : fal.isAligned p.ptr.thin_pointer.addr = true :=
        Align.isAligned_of_le hle halP_addr
      have hdiv_base : fal.bytes ∣ p.ptr.thin_pointer.addr := by
        simp only [Align.isAligned, beq_iff_eq] at hal_base
        exact Int.dvd_of_emod_eq_zero hal_base
      have hdiv_sum : fal.bytes ∣ p.ptr.thin_pointer.addr + f.1.bytes :=
        Int.dvd_add hdiv_base hdvd
      simp only [Align.isAligned, beq_iff_eq]
      exact Int.emod_eq_zero_of_dvd hdiv_sum
    refine ⟨?_, hal_fld⟩
    unfold tupleFieldsAligned
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, hlay0]
    exact ⟨hal_fld (off0, I.resolvedTy.ty) (by simp) sz0 al0 hlay0,
      hal_fld (off1, I.resolvedTy.ty) (by simp) sz0 al0 hlay0⟩

private theorem borrows_polyNoTrees0_resolve {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    {I : SemTyInterp X86_64 GF pc} (hI0 : κ.tyArgs[0]? = some I)
    {rty0 : ResolvedTy} (hres0 : κ.resolvePoly? 0 false = .ok rty0) :
    ∃ r_nt,
      TyApp.resolve? X86_64 pc κ
        (TyApp.polyNoTrees 0 ((List.range κ.tyArgs.length).map .base) κ.constArgs
          ((List.range κ.traitArgs.length).map .clause)) true 64 = .ok r_nt ∧
        r_nt.ty = rty0.ty ∧ r_nt.pointee = rty0.pointee ∧ r_nt.isPointeeOnly = false := by
  have hrl := resolveList?_ofPoly_base κ (T := X86_64) (pc := pc) 64
  have htrs := resolveTraitArgs?_ofPoly_clause κ (T := X86_64) (pc := pc)
  have hgp0 : getPolyTy? pc.bundle 0 = .ok (.TypeVar 0 0) := by rw [hbundle]; exact borrows_getPolyTy0 o
  have hmap : κ.monoEnv.tyArgs[0]? = some I.resolvedTy := by dsimp only [InstCtx.monoEnv]; simp [hI0]
  unfold TyApp.resolve?
  rw [hrl, htrs]
  dsimp only [bind, Except.bind, Pure.pure, Except.pure]
  have hrl_p : (κ.tyArgs.map (·.resolvedTy))[0]? = some I.resolvedTy := by simp [hI0]
  unfold MiniRust.Poly.resolvePoly?
  rw [hgp0]
  dsimp only [bind, Except.bind, Pure.pure, Except.pure]
  rw [hrl_p]
  dsimp only
  unfold InstCtx.resolvePoly? MiniRust.Poly.resolvePoly? at hres0
  rw [hgp0] at hres0
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hres0
  rw [hmap] at hres0
  dsimp only at hres0
  cases hpo : I.resolvedTy.isPointeeOnly
  · simp only [hpo, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hres0
    injection hres0 with hres0_eq
    subst hres0_eq
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · simp [hpo, throw, throwThe, MonadExceptOf.throw] at hres0

theorem borrows_pair_fieldApp_eq {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    {trIds : List TraitRefId} {rTraits' : List ResolvedTraitRef}
    {I : SemTyInterp X86_64 GF pc} (hI0 : κ.tyArgs[0]? = some I)
    {rty0 : ResolvedTy} (hres0 : κ.resolvePoly? 0 false = .ok rty0)
    (hct : resolveConstsAndTraitsLocal X86_64 pc.bundle κ.monoEnv [] trIds 63 = .ok ([], rTraits')) :
    let tyApps := (List.range κ.tyArgs.length).map TyApp.base
    let trArgs := (List.range κ.traitArgs.length).map TraitArg.clause
    let subApps := mkAdtSubApps pc.bundle borrowsPairAdtDecl [0] tyApps κ.constArgs trArgs
    let subTrArgs := buildTraitArgs pc.bundle tyApps κ.constArgs trArgs trIds rTraits'
    let fApp := TyApp.poly 0 subApps [] subTrArgs
    (∃ rtyF, TyApp.resolve? X86_64 pc κ fApp false 64 = .ok rtyF ∧
        rtyF.ty = I.resolvedTy.ty ∧ rtyF.pointee = I.resolvedTy.pointee) ∧
      (∀ γt p, (evalTyAppPreds κ fApp).ownPlace γt p .bot =
        live_place_pts_uninit X86_64 pc.env p (.own 1) I.resolvedTy.ty) ∧
      (∀ γt p {v : LLBCVal}, v ≠ .bot → v.hasOuterLoan = false →
        (evalTyAppPreds κ fApp).ownPlace γt p v = I.ownPlace γt p v) ∧
      (∀ (af : Nat) v mv, 0 < af → concretizesApp κ fApp v mv af = I.concretizes v mv) ∧
      (∀ γt {v : LLBCVal}, v ≠ .bot → v.hasOuterLoan = false →
        (evalTyAppPreds κ fApp).ownNoAddr γt v = I.ownNoAddr γt v) := by
  intro tyApps trArgs subApps subTrArgs fApp
  have hgp0 : getPolyTy? pc.bundle 0 = .ok (.TypeVar 0 0) := by rw [hbundle]; exact borrows_getPolyTy0 o
  have hsub_eq : subApps = [TyApp.polyNoTrees 0 tyApps κ.constArgs trArgs] := by
    have hpo_f : pc.bundle.hasPointeeOnly = false := by rw [hbundle]; exact borrows_hasPointeeOnly_false o
    simp only [subApps, mkAdtSubApps, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      hpo_f, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, TyApp.polyWith]
  obtain ⟨r_nt, hr_nt, hr_nt_ty, hr_nt_pt, hr_nt_po⟩ := borrows_polyNoTrees0_resolve κ hbundle hI0 hres0
  have hrl_sub : TyApp.resolveList? X86_64 pc κ subApps true 64 = .ok [r_nt] := by
    rw [hsub_eq, TyApp.resolveList?, hr_nt]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [TyApp.resolveList?]
    rfl
  have htrs0 := resolveTraitArgs?_ofPoly_clause κ (T := X86_64) (pc := pc)
  have htrs_sub : TyApp.resolveTraitArgs? X86_64 pc κ subTrArgs = .ok rTraits' := by
    have hct' : resolveConstsAndTraits X86_64 pc.bundle
        { tyArgs := κ.tyArgs.map (·.resolvedTy), constArgs := κ.constArgs,
          traitArgs := κ.traitArgs.map (·.resolvedRef) } [] trIds 63 = .ok ([], rTraits') := hct
    exact resolveTraitArgs?_buildTraitArgs κ htrs0 hct'
  have hr0_ty_pt := borrows_resolve_var0 κ hbundle hI0 hres0
  have hrl0 : TyApp.resolveList? X86_64 pc κ tyApps true 64 = .ok (κ.tyArgs.map (·.resolvedTy)) :=
    resolveList?_ofPoly_base κ (T := X86_64) (pc := pc) 64
  have htrs0' : TyApp.resolveTraitArgs? X86_64 pc κ trArgs = .ok (κ.traitArgs.map (·.resolvedRef)) := htrs0
  have hrl0' : TyApp.resolveList? X86_64 pc κ tyApps true 64 = .ok (κ.tyArgs.map (·.resolvedTy)) := hrl0
  have hpo_f : I.resolvedTy.isPointeeOnly = false := by
    cases hpo : I.resolvedTy.isPointeeOnly
    · exact rfl
    · unfold InstCtx.resolvePoly? MiniRust.Poly.resolvePoly? at hres0
      rw [hgp0] at hres0; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hres0
      have hmap' : κ.monoEnv.tyArgs[0]? = some I.resolvedTy := by dsimp only [InstCtx.monoEnv]; simp [hI0]
      rw [hmap'] at hres0
      simp [hpo, throw, throwThe, MonadExceptOf.throw] at hres0
  have hresF_ex : ∃ rtyF, TyApp.resolve? X86_64 pc κ fApp false 64 = .ok rtyF ∧
      rtyF.ty = r_nt.ty ∧ rtyF.pointee = r_nt.pointee := by
    unfold TyApp.resolve?
    rw [hrl_sub, htrs_sub]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp0]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    simp only [List.getElem?_cons_zero, hr_nt_po, bne_self_eq_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨rtyF, hresF, hrF_ty, hrF_pt⟩ := hresF_ex
  have hinner_ex : ∃ rtyI,
      TyApp.resolve? X86_64 pc κ (TyApp.polyNoTrees 0 tyApps κ.constArgs trArgs) false 64 = .ok rtyI := by
    have hmap : (κ.tyArgs.map (·.resolvedTy))[0]? = some I.resolvedTy := by simp [hI0]
    unfold TyApp.resolve?
    rw [hrl0, htrs0]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp0]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [hmap]
    simp only [hpo_f, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨rtyI, hinner_res⟩ := hinner_ex
  have hresF' : TyApp.resolve? X86_64 pc κ (TyApp.poly 0 subApps [] subTrArgs) false 64 = .ok rtyF := hresF
  have hinner_conc : ∀ af v mv, 0 < af →
      concretizesApp κ (TyApp.polyNoTrees 0 tyApps κ.constArgs trArgs) v mv af = I.concretizes v mv := by
    intro af v mv _
    have hlen0 : 0 < κ.tyArgs.length := (List.getElem?_eq_some_iff.mp hI0).1
    have harg0 : tyApps[0]? = some (.base 0) := by simp [tyApps, hlen0]
    rw [concretizesApp_polyNoTrees]
    unfold concretizesPolyApp
    simp only [TyApp.polyWith_false, hinner_res, hrl0', htrs0', hgp0, beq_self_eq_true, ↓reduceIte]
    split
    · rename_i a ha; rw [harg0] at ha; cases ha; rw [concretizesApp.eq_def]; simp only [hI0]
    · rename_i hn; rw [harg0] at hn; cases hn
  have hinner_na : ∀ γt {v : LLBCVal}, v ≠ .bot → v.hasOuterLoan = false →
      (evalTyAppPreds κ (TyApp.polyNoTrees 0 tyApps κ.constArgs trArgs)).ownNoAddr γt v = I.ownNoAddr γt v := by
    intro γt v hne hno
    have hlen0 : 0 < κ.tyArgs.length := (List.getElem?_eq_some_iff.mp hI0).1
    have harg0 : tyApps[0]? = some (.base 0) := by simp [tyApps, hlen0]
    rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_polyNoTrees]
    unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_false, hinner_res, hrl0', htrs0', hgp0, beq_self_eq_true, ↓reduceIte]
    cases v with
    | bot => exact absurd rfl hne
    | loanMut _ => simp [LLBCVal.hasOuterLoan] at hno
    | loanShr _ _ => simp [LLBCVal.hasOuterLoan] at hno
    | _ =>
      dsimp only
      split
      · rename_i a ha; rw [harg0] at ha; cases ha; rw [evalOwnNoAddr.eq_def]; simp only [hI0]
      · rename_i hn; rw [harg0] at hn; cases hn
  have hinner_pl : ∀ γt p {v : LLBCVal}, v ≠ .bot → v.hasOuterLoan = false →
      (evalTyAppPreds κ (TyApp.polyNoTrees 0 tyApps κ.constArgs trArgs)).ownPlace γt p v = I.ownPlace γt p v := by
    intro γt p v hne hno
    have hlen0 : 0 < κ.tyArgs.length := (List.getElem?_eq_some_iff.mp hI0).1
    have harg0 : tyApps[0]? = some (.base 0) := by simp [tyApps, hlen0]
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_polyNoTrees]
    unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_false, hinner_res, hrl0', htrs0', hgp0, beq_self_eq_true, ↓reduceIte]
    cases v with
    | bot => exact absurd rfl hne
    | loanMut _ => simp [LLBCVal.hasOuterLoan] at hno
    | loanShr _ _ => simp [LLBCVal.hasOuterLoan] at hno
    | _ =>
      dsimp only
      split
      · rename_i a ha; rw [harg0] at ha; cases ha; rw [evalOwnPlace.eq_def]; simp only [hI0]
      · rename_i hn; rw [harg0] at hn; cases hn
  have hsub0 : subApps[0]? = some (TyApp.polyNoTrees 0 tyApps κ.constArgs trArgs) := by rw [hsub_eq]; rfl
  refine ⟨⟨rtyF, hresF, hrF_ty.trans (hr_nt_ty.trans hr0_ty_pt.1), hrF_pt.trans (hr_nt_pt.trans hr0_ty_pt.2)⟩, ?_, ?_, ?_, ?_⟩
  · intro γt p
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
    unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hresF', hrl_sub, htrs_sub, hgp0]
    rw [hrF_ty, hr_nt_ty, hr0_ty_pt.1]
  · intro γt p v hne hno
    rw [evalTyAppPreds_poly_ownPlace_typeVar κ hresF' hrl_sub htrs_sub hgp0 hsub0 γt p hne hno]
    exact hinner_pl γt p hne hno
  · intro af v mv haf
    rw [concretizesApp_poly]
    unfold concretizesPolyApp
    simp only [TyApp.polyWith_true, hresF', hrl_sub, htrs_sub, hgp0, beq_self_eq_true, ↓reduceIte]
    split
    · rename_i a ha; rw [hsub0] at ha; cases ha; exact hinner_conc af v mv haf
    · rename_i hn; rw [hsub0] at hn; cases hn
  · intro γt v hne hno
    rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]
    unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, hresF', hrl_sub, htrs_sub, hgp0, beq_self_eq_true, ↓reduceIte]
    cases v with
    | bot => exact absurd rfl hne
    | loanMut _ => simp [LLBCVal.hasOuterLoan] at hno
    | loanShr _ _ => simp [LLBCVal.hasOuterLoan] at hno
    | _ =>
      dsimp only
      split
      · rename_i a ha; rw [hsub0] at ha; cases ha; rw [← evalTyAppPreds_ownNoAddr]; exact hinner_na γt hne hno
      · rename_i hn; rw [hsub0] at hn; cases hn

theorem borrows_pair_ownPlace_to_uninit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    (hsem1 : sem.adtEnv 1 = none)
    {id : PolyTyId} {trIds : List TraitRefId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt 1 [0] [] trIds))
    {I : SemTyInterp X86_64 GF pc} (hI0 : κ.tyArgs[0]? = some I)
    {rty0 rtyPair : ResolvedTy}
    (hres0 : κ.resolvePoly? 0 false = .ok rty0)
    (hresP : κ.resolvePoly? id false = .ok rtyPair)
    {off0 off1 : Offset} {head : TupleHeadLayout} {rTraits' : List ResolvedTraitRef}
    (htup : rtyPair.ty = .Tuple [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head none)
    (hwf : rtyPair.ty.Wf X86_64 pc.env.prog)
    (hct : resolveConstsAndTraitsLocal X86_64 pc.bundle κ.monoEnv [] trIds 63 = .ok ([], rTraits'))
    (γt : LLBCThreadId) (p : MrPlace)
    (hal_tup : tupleFieldsAligned X86_64 p [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] = true)
    (hal_fld : ∀ f ∈ ([(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] : List (Offset × _root_.MiniRust.Ty)),
      ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) →
        fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) :
    ownValPlace κ γt p id (.tuple [.bot, .bot]) ⊢@{IProp GF}
      live_place_pts_uninit X86_64 pc.env p (.own 1) rtyPair.ty := by
  have hadt : findAdt? pc.bundle 1 = .ok borrowsPairAdtDecl := by rw [hbundle]; exact borrows_adt1_find o
  have hresP_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ id) false 64 = .ok rtyPair :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hresP
  dsimp only [TyApp.ofPoly] at hresP_app
  have hrl0 := resolveList?_ofPoly_base κ (T := X86_64) (pc := pc) 64
  have htrs0 := resolveTraitArgs?_ofPoly_clause κ (T := X86_64) (pc := pc)
  have hct' : resolveConstsAndTraitsLocal X86_64 pc.bundle
      { tyArgs := κ.tyArgs.map (·.resolvedTy), constArgs := κ.constArgs,
        traitArgs := κ.traitArgs.map (·.resolvedRef) } [] trIds 63 = .ok ([], rTraits') := hct
  have ⟨_, hf_bot, _, _, _⟩ := borrows_pair_fieldApp_eq κ hbundle hI0 hres0 hct
  unfold ownValPlace TyApp.ofPoly
  rw [evalTyAppPreds_poly_ownPlace_struct_aligned κ hresP_app hrl0 htrs0 hgp hadt
    borrows_adt1_fields hct' hsem1 borrows_adt1_notBox borrows_adt1_notUC htup γt p
    [.bot, .bot] ⟨rfl, rfl⟩ hal_tup]
  iintro ⟨%allocId, %allocOff, #Hmeta, Hfields, Hgaps⟩
  rw [htup]
  iapply (live_place_pts_uninit_tuple_split pc.env p (.own 1)
    [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head (htup ▸ hwf) hal_fld).mpr
  iexists allocId, allocOff
  isplitr [Hfields Hgaps]; · rw [← htup]; iexact Hmeta
  isplitl [Hfields]
  · irevert Hfields
    simp only [List.map_cons, List.map_nil]
    rw [evalOwnPlaceFieldList.eq_2]
    iintro ⟨Hf0, Hfields1⟩
    irevert Hfields1
    rw [evalOwnPlaceFieldList.eq_2]
    iintro ⟨Hf1, _⟩
    have hf0_eq : evalOwnPlace κ (evalTyAppPreds κ) (TyApp.poly 0
        (mkAdtSubApps pc.bundle borrowsPairAdtDecl [0]
          ((List.range κ.tyArgs.length).map TyApp.base) κ.constArgs
          ((List.range κ.traitArgs.length).map TraitArg.clause))
        [] (buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map TyApp.base) κ.constArgs
          ((List.range κ.traitArgs.length).map TraitArg.clause) trIds rTraits'))
        γt (placeOffset p off0) .bot =
        live_place_pts_uninit X86_64 pc.env (placeOffset p off0) (.own 1) I.resolvedTy.ty := by
      rw [← evalTyAppPreds_ownPlace]; exact hf_bot γt (placeOffset p off0)
    have hf1_eq : evalOwnPlace κ (evalTyAppPreds κ) (TyApp.poly 0
        (mkAdtSubApps pc.bundle borrowsPairAdtDecl [0]
          ((List.range κ.tyArgs.length).map TyApp.base) κ.constArgs
          ((List.range κ.traitArgs.length).map TraitArg.clause))
        [] (buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map TyApp.base) κ.constArgs
          ((List.range κ.traitArgs.length).map TraitArg.clause) trIds rTraits'))
        γt (placeOffset p off1) .bot =
        live_place_pts_uninit X86_64 pc.env (placeOffset p off1) (.own 1) I.resolvedTy.ty := by
      rw [← evalTyAppPreds_ownPlace]; exact hf_bot γt (placeOffset p off1)
    irevert Hf0 Hf1
    rw [hf0_eq, hf1_eq]
    iintro Hf0 Hf1
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_nil.to_eq]
    isplitl [Hf0]; · iexact Hf0
    isplitl [Hf1]; · iexact Hf1
    itrivial
  · iexact Hgaps

theorem borrows_pair_concretizes_intro {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    (hsem1 : sem.adtEnv 1 = none)
    {id : PolyTyId} {trIds : List TraitRefId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt 1 [0] [] trIds))
    {I : SemTyInterp X86_64 GF pc} (hI0 : κ.tyArgs[0]? = some I)
    {rty0 rtyPair : ResolvedTy}
    (hres0 : κ.resolvePoly? 0 false = .ok rty0)
    (hresP : κ.resolvePoly? id false = .ok rtyPair)
    {off0 off1 : Offset} {head : TupleHeadLayout} {rTraits' : List ResolvedTraitRef}
    (htup : rtyPair.ty = .Tuple [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head none)
    (hct : resolveConstsAndTraitsLocal X86_64 pc.bundle κ.monoEnv [] trIds 63 = .ok ([], rTraits'))
    (v0 v1 : LLBCVal) (mv0 mv1 : MrValue) :
    ⊢@{IProp GF} concretizesPoly κ 0 v0 mv0 -∗ concretizesPoly κ 0 v1 mv1 -∗
      val_valid X86_64 pc.env (.Tuple [mv0, mv1]) rtyPair.ty -∗
      concretizesPoly κ id (.tuple [v0, v1]) (.Tuple [mv0, mv1]) := by
  have hadt : findAdt? pc.bundle 1 = .ok borrowsPairAdtDecl := by rw [hbundle]; exact borrows_adt1_find o
  have hresP_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ id) false 64 = .ok rtyPair :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hresP
  dsimp only [TyApp.ofPoly] at hresP_app
  have hrl0 := resolveList?_ofPoly_base κ (T := X86_64) (pc := pc) 64
  have htrs0 := resolveTraitArgs?_ofPoly_clause κ (T := X86_64) (pc := pc)
  have hct' : resolveConstsAndTraitsLocal X86_64 pc.bundle
      { tyArgs := κ.tyArgs.map (·.resolvedTy), constArgs := κ.constArgs,
        traitArgs := κ.traitArgs.map (·.resolvedRef) } [] trIds 63 = .ok ([], rTraits') := hct
  have ⟨_, _, _, hf_conc, _⟩ := borrows_pair_fieldApp_eq κ hbundle hI0 hres0 hct
  have hc0 := borrows_var0_concretizes κ hbundle hI0 hres0
  have htarget : concretizesPoly κ id (.tuple [v0, v1]) (.Tuple [mv0, mv1]) =
      iprop(⌜True ∧ True⌝ ∗
        ((I.concretizes v0 mv0 ∗ (I.concretizes v1 mv1 ∗ emp)) ∗
        val_valid X86_64 pc.env (.Tuple [mv0, mv1]) rtyPair.ty)) := by
    unfold concretizesPoly TyApp.ofPoly
    rw [concretizesApp_poly]
    unfold concretizesPolyApp
    simp only [TyApp.polyWith_true, hresP_app, hrl0, htrs0, hgp, hadt, hct', hsem1,
      borrows_adt1_notBox, borrows_adt1_notUC, borrows_adt1_fields, htup,
      Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
    simp only [List.map_cons, List.map_nil]
    have hnil : concretizesList κ 64 [] [] [] = iprop(emp) := by
      rw [concretizesList.eq_def]
    rw [concretizesList.eq_2, concretizesList.eq_2, hnil]
    rw [hf_conc 64 v0 mv0 (by omega), hf_conc 64 v1 mv1 (by omega)]
  rw [htarget]
  iintro #Hc0 #Hc1 #Hvv
  isplitr
  · ipureintro; exact ⟨trivial, trivial⟩
  isplitl [Hc0 Hc1]
  · isplitl [Hc0]; · rw [← hc0]; iexact Hc0
    isplitl [Hc1]; · rw [← hc0]; iexact Hc1
    iempintro
  · iexact Hvv

theorem borrows_pair_ownNoAddr_intro {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    (hsem1 : sem.adtEnv 1 = none)
    {id : PolyTyId} {trIds : List TraitRefId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt 1 [0] [] trIds))
    {I : SemTyInterp X86_64 GF pc} (hI0 : κ.tyArgs[0]? = some I)
    {rty0 rtyPair : ResolvedTy}
    (hres0 : κ.resolvePoly? 0 false = .ok rty0)
    (hresP : κ.resolvePoly? id false = .ok rtyPair)
    {off0 off1 : Offset} {head : TupleHeadLayout} {rTraits' : List ResolvedTraitRef}
    (htup : rtyPair.ty = .Tuple [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head none)
    (hct : resolveConstsAndTraitsLocal X86_64 pc.bundle κ.monoEnv [] trIds 63 = .ok ([], rTraits'))
    (γt : LLBCThreadId) {v0 v1 : LLBCVal}
    (h0_ne : v0 ≠ .bot) (h0_no : v0.hasOuterLoan = false)
    (h1_ne : v1 ≠ .bot) (h1_no : v1.hasOuterLoan = false) :
    ⊢@{IProp GF} I.ownNoAddr γt v0 -∗ I.ownNoAddr γt v1 -∗
      ownValNoAddr κ γt id (.tuple [v0, v1]) := by
  have hadt : findAdt? pc.bundle 1 = .ok borrowsPairAdtDecl := by rw [hbundle]; exact borrows_adt1_find o
  have hresP_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ id) false 64 = .ok rtyPair :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hresP
  dsimp only [TyApp.ofPoly] at hresP_app
  have hrl0 := resolveList?_ofPoly_base κ (T := X86_64) (pc := pc) 64
  have htrs0 := resolveTraitArgs?_ofPoly_clause κ (T := X86_64) (pc := pc)
  have hct' : resolveConstsAndTraitsLocal X86_64 pc.bundle
      { tyArgs := κ.tyArgs.map (·.resolvedTy), constArgs := κ.constArgs,
        traitArgs := κ.traitArgs.map (·.resolvedRef) } [] trIds 63 = .ok ([], rTraits') := hct
  have ⟨_, _, _, _, hf_na⟩ := borrows_pair_fieldApp_eq κ hbundle hI0 hres0 hct
  have htarget : ownValNoAddr κ γt id (.tuple [v0, v1]) =
      iprop(⌜True⌝ ∗ (I.ownNoAddr γt v0 ∗ (I.ownNoAddr γt v1 ∗ emp))) := by
    unfold ownValNoAddr TyApp.ofPoly
    rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]
    unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, hresP_app, hrl0, htrs0, hgp, hadt, hct', hsem1,
      borrows_adt1_notBox, borrows_adt1_notUC, borrows_adt1_fields, htup,
      Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
    simp only [List.map_cons, List.map_nil]
    rw [evalOwnNoAddrList.eq_2, evalOwnNoAddrList.eq_2, evalOwnNoAddrList.eq_1]
    rw [← evalTyAppPreds_ownNoAddr, ← evalTyAppPreds_ownNoAddr]
    rw [hf_na γt h0_ne h0_no, hf_na γt h1_ne h1_no]
  rw [htarget]
  iintro H0 H1
  isplitr; · (ipureintro; trivial)
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  iempintro

theorem borrows_pair_hasHolePlace_field {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    (hsem1 : sem.adtEnv 1 = none)
    {id : PolyTyId} {trIds : List TraitRefId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt 1 [0] [] trIds))
    {I : SemTyInterp X86_64 GF pc} (_hI0 : κ.tyArgs[0]? = some I)
    {rtyPair : ResolvedTy} (hresP : κ.resolvePoly? id false = .ok rtyPair)
    {off0 off1 : Offset} {head : TupleHeadLayout} {rTraits' : List ResolvedTraitRef}
    (htup : rtyPair.ty = .Tuple [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head none)
    (hct : resolveConstsAndTraitsLocal X86_64 pc.bundle κ.monoEnv [] trIds 63 = .ok ([], rTraits'))
    (p : MrPlace) (hal_tup : tupleFieldsAligned X86_64 p [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] = true)
    (v0 v1 : LLBCVal) (i : Nat) {offi : Offset} {vi : LLBCVal}
    (hsfi : ([(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] : List (Offset × _root_.MiniRust.Ty))[i]? = some (offi, I.resolvedTy.ty))
    (hvi : ([v0, v1] : List LLBCVal)[i]? = some vi) :
    let tyApps := (List.range κ.tyArgs.length).map TyApp.base;
    let trArgs := (List.range κ.traitArgs.length).map (@TraitArg.clause TyApp);
    let subApps := mkAdtSubApps pc.bundle borrowsPairAdtDecl [0] tyApps κ.constArgs trArgs;
    let subTrArgs := buildTraitArgs pc.bundle tyApps κ.constArgs trArgs trIds rTraits';
    let fApp := TyApp.poly 0 subApps [] subTrArgs;
    ⊢@{IProp GF} HasHolePlace κ (TyApp.ofPoly κ id) p (.tuple [v0, v1]) [.field i] fApp (placeOffset p offi) vi := by
  dsimp only
  let tyApps := (List.range κ.tyArgs.length).map TyApp.base
  let trArgs := (List.range κ.traitArgs.length).map (@TraitArg.clause TyApp)
  let subApps := mkAdtSubApps pc.bundle borrowsPairAdtDecl [0] tyApps κ.constArgs trArgs
  let subTrArgs := buildTraitArgs pc.bundle tyApps κ.constArgs trArgs trIds rTraits'
  let fApp := TyApp.poly 0 subApps [] subTrArgs
  have hadt : findAdt? pc.bundle 1 = .ok borrowsPairAdtDecl := by rw [hbundle]; exact borrows_adt1_find o
  have hresP_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ id) false 64 = .ok rtyPair :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hresP
  have hrl0 := resolveList?_ofPoly_base κ (T := X86_64) (pc := pc) 64
  have htrs0 := resolveTraitArgs?_ofPoly_clause κ (T := X86_64) (pc := pc)
  have hct' : resolveConstsAndTraitsLocal X86_64 pc.bundle
      { tyArgs := κ.tyArgs.map (·.resolvedTy), constArgs := κ.constArgs,
        traitArgs := κ.traitArgs.map (·.resolvedRef) } [] trIds 63 = .ok ([], rTraits') := hct
  have hti : (([0, 0] : List PolyTyId).map (fun fid => TyApp.poly fid subApps [] subTrArgs))[i]? = some fApp := by
    rcases i with _ | _ | k
    · rfl
    · rfl
    · simp at hvi
  unfold HasHolePlace
  iexists []
  isplitr
  · ipureintro
    exact .field hresP_app hrl0 htrs0 hgp hadt borrows_adt1_fields hct' hsem1
      borrows_adt1_notBox borrows_adt1_notUC htup rfl rfl hal_tup hti hsfi hvi (.nil _ _ _)
  · exact BIBase.Entails.rfl

end SwapPairByVal

section SwapPairByValVerify

open MiniRust.LLBC

private theorem borrows_val_valid_pair {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) {pairTy ty0 : _root_.MiniRust.Ty}
    {off0 off1 : Offset} {head : TupleHeadLayout}
    (htup : pairTy = .Tuple [(off0, ty0), (off1, ty0)] head none)
    (mv0 mv1 : MrValue) :
    val_valid X86_64 env mv0 ty0 -∗
    val_valid X86_64 env mv1 ty0 -∗
    (val_valid X86_64 env (.Tuple [mv0, mv1]) pairTy : IProp GF) := by
  rw [htup]
  have hvv : val_valid (GF := GF) X86_64 env (.Tuple [mv0, mv1]) (.Tuple [(off0, ty0), (off1, ty0)] head none) =
      iprop(⌜SpecList.len [mv0, mv1] = SpecList.len [(off0, ty0), (off1, ty0)]⌝ ∗
        val_valid X86_64 env mv0 ty0 ∗ val_valid X86_64 env mv1 ty0 ∗ emp) := by
    rw [val_valid.eq_def]
    simp only [tuple_fields_valid]
  rw [hvv]
  iintro H0 H1
  isplitr; · ipureintro; rfl
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  iempintro

private theorem borrows_list_map_sum_zero {α : Type} (f : α → Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x = 0) → (l.map f).sum = 0 := by
  intro l hl
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons, hl a (by simp), Nat.zero_add]
    exact ih (fun x hx => hl x (by simp [hx]))

private theorem borrows_gap_has_pos {totalSize : Size} {ivs : List (Offset × Size)}
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw))
    (hzeros : ∀ iv ∈ ivs, iv.2.bytesNat = 0)
    (hpos : 0 < totalSize.bytesNat) :
    ∃ g ∈ complementGaps totalSize ivs, 0 < g.2.bytesNat := by
  have hsum := complementGaps_sum totalSize ivs hb hpw
  have hzero_sum : (ivs.map (fun iv => iv.2.bytesNat)).sum = 0 :=
    borrows_list_map_sum_zero (fun iv => iv.2.bytesNat) ivs hzeros
  rw [hzero_sum, Nat.zero_add] at hsum
  exact Classical.byContradiction fun hnone => by
    have hall0 : ∀ g ∈ complementGaps totalSize ivs, g.2.bytesNat = 0 := by
      intro g hg
      exact Classical.byContradiction fun hg0 => hnone ⟨g, hg, Nat.pos_of_ne_zero hg0⟩
    have hgap_sum : ((complementGaps totalSize ivs).map (fun g => g.2.bytesNat)).sum = 0 :=
      borrows_list_map_sum_zero (fun g => g.2.bytesNat) (complementGaps totalSize ivs) hall0
    change (List.map (fun g => g.2.bytesNat) (complementGaps totalSize ivs)).sum = totalSize.bytesNat at hsum
    omega

private theorem borrows_bigSepL_extract_mem {GF : BundledGFunctors} {α : Type}
    (P : Nat → α → IProp GF) :
    ∀ (k : Nat) (l : List α) {x : α}, x ∈ l →
      ([∗list] idx ↦ y ∈ l, P (k + idx) y) ⊢@{IProp GF}
        ∃ idx₀, P (k + idx₀) x ∗ (P (k + idx₀) x -∗ ([∗list] idx ↦ y ∈ l, P (k + idx) y)) := by
  intro k l
  induction l generalizing k with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    intro x hx
    rw [BigSepL.bigSepL_cons.to_eq]
    simp only [Nat.add_zero]
    have hshift : ([∗list] idx ↦ y ∈ rest, P (k + (idx + 1)) y) =
        ([∗list] idx ↦ y ∈ rest, P (k + 1 + idx) y) := by
      congr 1; funext idx y; simp only [Nat.add_assoc, Nat.add_comm 1 idx]
    rw [hshift]
    rcases List.mem_cons.mp hx with rfl | hrest
    · iintro ⟨Ha, Hrest⟩
      iexists 0
      isplitl [Ha]; · simp only [Nat.add_zero]; iexact Ha
      iintro Ha'
      isplitl [Ha']; · simp only [Nat.add_zero]; iexact Ha'
      iexact Hrest
    · iintro ⟨Ha, Hrest⟩
      icases ih (k + 1) hrest $$ Hrest with ⟨%idx₀, Hx, Hback⟩
      iexists (idx₀ + 1)
      have heq : k + (idx₀ + 1) = k + 1 + idx₀ := by omega
      rw [heq]
      isplitl [Hx]; · iexact Hx
      iintro Hx'
      isplitl [Ha]; · iexact Ha
      iapply Hback $$ Hx'

private theorem borrows_pair_f0_bot_inbounds_acc {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    (hsem1 : sem.adtEnv 1 = none)
    {idP : PolyTyId} {trIds : List TraitRefId}
    (hgp : getPolyTy? pc.bundle idP = .ok (.Adt 1 [0] [] trIds))
    {I : SemTyInterp X86_64 GF pc} (hI0 : κ.tyArgs[0]? = some I)
    {rty0 rtyPair : ResolvedTy}
    (hres0 : κ.resolvePoly? 0 false = .ok rty0)
    (hresP : κ.resolvePoly? idP false = .ok rtyPair)
    {off0 off1 : Offset} {head : TupleHeadLayout} {rTraits' : List ResolvedTraitRef}
    (htup : rtyPair.ty = .Tuple [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head none)
    (hwf : rtyPair.ty.Wf X86_64 pc.env.prog)
    {sz0 szP : Size} {al0 alP : Align}
    (hlay0 : I.resolvedTy.ty.layout? X86_64 = some (.Sized sz0 al0))
    (hlayP : rtyPair.ty.layout? X86_64 = some (.Sized szP alP))
    (hct : resolveConstsAndTraitsLocal X86_64 pc.bundle κ.monoEnv [] trIds 63 = .ok ([], rTraits'))
    (γt : LLBCThreadId) (id : AllocId) (ba : Address)
    (hal_tup : tupleFieldsAligned X86_64 (stackPlace id ba) [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] = true)
    (hoff0_le : off0 ≤ szP)
    (v0 : LLBCVal) :
    alloc_info (T := X86_64) id .Stack ba szP alP -∗
    ownValPlace κ γt (stackPlace id ba) idP (.tuple [v0, .bot]) -∗
    ∃ dq,
      ptr_inbounds_alive X86_64 (stackPlace id ba).ptr.thin_pointer off0.bytes dq ∗
      (ptr_inbounds_alive X86_64 (stackPlace id ba).ptr.thin_pointer off0.bytes dq -∗
        ownValPlace κ γt (stackPlace id ba) idP (.tuple [v0, .bot])) := by
  iintro #Hinfo Hown
  by_cases hoff0_z : off0.bytes = 0
  · rw [hoff0_z]
    iexists .discard
    isplitr
    · unfold ptr_inbounds_alive; simp only [↓reduceIte]; itrivial
    · iintro _; iexact Hown
  · have hoff0_pos : 0 < off0.bytes := by
      have : 0 ≤ off0.bytes := by simp [Size.bytes]
      omega
    have hszP_pos : 0 < szP.bytesNat := by
      have : off0.raw ≤ szP.raw := hoff0_le
      change 0 < (off0.raw : Int) at hoff0_pos
      change 0 < szP.raw
      omega
    have hadt : findAdt? pc.bundle 1 = .ok borrowsPairAdtDecl := by rw [hbundle]; exact borrows_adt1_find o
    have hresP_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ idP) false 64 = .ok rtyPair :=
      (TyApp.resolve?_ofPoly pc κ idP false 64).trans hresP
    have hrl0 := resolveList?_ofPoly_base κ (T := X86_64) (pc := pc) 64
    have htrs0 := resolveTraitArgs?_ofPoly_clause κ (T := X86_64) (pc := pc)
    have hct' : resolveConstsAndTraitsLocal X86_64 pc.bundle
        { tyArgs := κ.tyArgs.map (·.resolvedTy), constArgs := κ.constArgs,
          traitArgs := κ.traitArgs.map (·.resolvedRef) } [] trIds 63 = .ok ([], rTraits') := hct
    have ⟨_, hf_bot, _, _, _⟩ := borrows_pair_fieldApp_eq κ hbundle hI0 hres0 hct
    have hown_eq' := evalTyAppPreds_poly_ownPlace_struct_aligned κ hresP_app hrl0 htrs0 hgp hadt
        borrows_adt1_fields hct' hsem1 borrows_adt1_notBox borrows_adt1_notUC htup γt (stackPlace id ba)
        [v0, .bot] ⟨rfl, rfl⟩ hal_tup
    irevert Hown
    rw [show ownValPlace κ γt (stackPlace id ba) idP (.tuple [v0, .bot]) =
      (evalTyAppPreds κ (TyApp.poly idP ((List.range κ.tyArgs.length).map TyApp.base) κ.constArgs
        ((List.range κ.traitArgs.length).map (@TraitArg.clause TyApp)))).ownPlace γt (stackPlace id ba)
          (.tuple [v0, .bot]) by rfl, hown_eq']
    iintro ⟨%allocId, %allocOff, #Hmeta, Hfields, Hgaps⟩
    have hpm_eq : place_meta (GF := GF) X86_64 (stackPlace id ba) rtyPair.ty allocId allocOff =
        iprop(∃ kind base_addr alloc_sz alloc_al size align,
          ⌜(stackPlace id ba).aligned = true ∧
            (stackPlace id ba).ptr.thin_pointer.provenance = some (allocId, ()) ∧
            allocOff.bytes = (stackPlace id ba).ptr.thin_pointer.addr - base_addr ∧
            rtyPair.ty.layout? X86_64 = some (.Sized size align) ∧
            rtyPair.ty.layout X86_64 = .ret (.Sized size align) ∧
            align.isAligned (stackPlace id ba).ptr.thin_pointer.addr = true⌝ ∗
          alloc_info (T := X86_64) allocId kind base_addr alloc_sz alloc_al) := by
      rw [place_meta.eq_def]
    ihave #Hmeta_cp := Hmeta
    irevert Hmeta_cp; rw [hpm_eq]
    iintro ⟨%kind_m, %ba_m, %asz_m, %aal_m, %sz_m, %al_m, ⟨_, %hprov_m, _, _, _, _⟩, _⟩
    have hid_eq : allocId = id := by cases hprov_m; rfl
    subst allocId
    have hne0 : off0.bytes ≠ 0 := hoff0_z
    have hpi0_eq : ∀ dq_x : DFrac,
        ptr_inbounds_alive (GF := GF) X86_64 (stackPlace id ba).ptr.thin_pointer off0.bytes dq_x =
        iprop(∃ id0 kind0 ba0 asz0 aal0,
          ⌜(stackPlace id ba).ptr.thin_pointer.provenance = some (id0, ()) ∧
            0 ≤ (stackPlace id ba).ptr.thin_pointer.addr - ba0 ∧
            ((stackPlace id ba).ptr.thin_pointer.addr - ba0) + (off0.bytes.natAbs : Int) ≤ asz0.bytes⌝ ∗
          alloc_info (T := X86_64) id0 kind0 ba0 asz0 aal0 ∗
          alloc_alive (T := X86_64) id0 kind0 asz0 dq_x) := by
      intro dq_x; unfold ptr_inbounds_alive; simp only [hne0, ↓reduceIte, hoff0_pos]
    by_cases hsz0_z : sz0.bytesNat = 0
    · obtain ⟨hf_wf, hpw⟩ := Ty.wf_tuple_none X86_64 pc.env.prog [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head (htup ▸ hwf)
      have hhead_al : head.headSizeAndAlign = (szP, alP) := by
        rw [htup] at hlayP; cases hlayP; rfl
      have hle_end : head.«end».raw ≤ szP.raw := by
        have h := Size.le_alignTo head.«end» head.align
        change head.«end».raw ≤ head.headSizeAndAlign.1.raw at h
        rw [hhead_al] at h; exact h
      have hiv_b : ∀ iv ∈ tupleFieldIntervals X86_64 [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)],
          iv.1.raw + iv.2.raw ≤ szP.raw := by
        intro iv hiv
        simp only [tupleFieldIntervals, List.mem_map] at hiv
        rcases hiv with ⟨⟨o, fty⟩, hf_mem, rfl⟩
        obtain ⟨_, fsz, fal, hfl, hfb⟩ := hf_wf (o, fty) hf_mem
        have : fty = I.resolvedTy.ty := by
          simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hf_mem
          rcases hf_mem with h | h <;> exact h.2
        subst this; rw [hfl] at *; simp only at hfb ⊢; omega
      have hiv_pw : (tupleFieldIntervals X86_64 [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)]).Pairwise
          (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) := by
        unfold tupleFieldIntervals; rw [List.pairwise_map]
        refine hpw.imp ?_
        intro ⟨o1, t1⟩ ⟨o2, t2⟩ ⟨sza, ala, szb, alb, h1, h2, hor⟩
        dsimp only at h1 h2 hor ⊢; rw [h1, h2]; exact hor
      have hiv_z : ∀ iv ∈ tupleFieldIntervals X86_64 [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)], iv.2.bytesNat = 0 := by
        intro iv hiv
        simp only [tupleFieldIntervals, List.mem_map] at hiv
        rcases hiv with ⟨⟨o, fty⟩, hf_mem, rfl⟩
        have : fty = I.resolvedTy.ty := by
          simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hf_mem
          rcases hf_mem with h | h <;> exact h.2
        subst this; rw [hlay0]; exact hsz0_z
      obtain ⟨g, hg_mem, hg_pos⟩ := borrows_gap_has_pos hiv_b hiv_pw hiv_z hszP_pos
      have hgap_mem : g ∈ tuplePaddingGaps X86_64 head [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] := by
        change g ∈ complementGaps head.headSizeAndAlign.1 (tupleFieldIntervals X86_64 [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)])
        rw [hhead_al]; exact hg_mem
      icases (borrows_bigSepL_extract_mem (fun _ g => iprop(∃ padBs, ⌜padBs.length = g.2.bytesNat⌝ ∗
          live_slice_pts X86_64 id ⟨allocOff.bytesNat + g.1.bytesNat⟩ (.own 1) padBs)) 0 _ hgap_mem) $$ Hgaps with
        ⟨%idx₀, ⟨%padBs, %hlen_p, Hsl⟩, Hback⟩
      have hpos_bs : 0 < padBs.length := by omega
      icases (live_slice_pts_to_raw_and_alive (T := X86_64) id ⟨allocOff.bytesNat + g.1.bytesNat⟩ (.own 1) padBs hpos_bs).mp $$ Hsl with
        ⟨%kind_sl, %ba_sl, %asz_sl, %aal_sl, %hpos_sl, #Hinfo_sl, Hraw_sl, Halive_sl⟩
      ihave %hagree_sl := alloc_info_agree (T := X86_64) id .Stack kind_sl ba ba_sl szP asz_sl alP aal_sl $$ Hinfo Hinfo_sl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hagree_sl
      let dq_sl := scaleDFrac (.own 1) (qpMulNat padBs.length hpos_bs (qp_nat_inv_default szP.bytesNat))
      iexists dq_sl
      isplitl [Halive_sl]
      · rw [hpi0_eq dq_sl]
        iexists id, .Stack, ba, szP, alP
        isplitr
        · ipureintro
          refine ⟨rfl, ?_, ?_⟩
          · simp [stackPlace, ThinPointer.widen]
          · simp [stackPlace, ThinPointer.widen, Size.bytes]; exact hoff0_le
        isplitr; · iexact Hinfo
        iexact Halive_sl
      · iintro Hpi'
        irevert Hpi'; rw [hpi0_eq dq_sl]
        iintro ⟨%id', %kind', %ba', %asz', %aal', ⟨%hprov', _, _⟩, #Hinfo', Halive'⟩
        have hid' : id' = id := by cases hprov'; rfl
        subst id'
        ihave %heq' := alloc_info_agree (T := X86_64) id .Stack kind' ba ba' szP asz' alP aal' $$ Hinfo Hinfo'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
        ihave Hsl' := (live_slice_pts_to_raw_and_alive (T := X86_64) id ⟨allocOff.bytesNat + g.1.bytesNat⟩ (.own 1) padBs hpos_bs).mpr
          $$ [Hraw_sl Halive']
        · iexists .Stack, ba, szP, alP
          isplitr; · ipureintro; exact hpos_sl
          isplitr; · iexact Hinfo_sl
          iframe Hraw_sl Halive'
        ihave Hgaps' := Hback $$ [Hsl']
        · iexists padBs; isplitr; · ipureintro; exact hlen_p
          iexact Hsl'
        iexists id, allocOff
        isplitr; · (rw [hpm_eq]; iexact Hmeta)
        iframe Hfields Hgaps'
    · have hsz0_pos : 0 < sz0.bytesNat := Nat.pos_of_ne_zero hsz0_z
      irevert Hfields
      simp only [List.map_cons, List.map_nil]
      rw [evalOwnPlaceFieldList.eq_2]
      iintro ⟨Hf0, Hfields1⟩
      irevert Hfields1
      rw [evalOwnPlaceFieldList.eq_2]
      iintro ⟨Hf1, Hfields2⟩
      have hf1_eq : evalOwnPlace κ (evalTyAppPreds κ) (TyApp.poly 0
          (mkAdtSubApps pc.bundle borrowsPairAdtDecl [0] ((List.range κ.tyArgs.length).map TyApp.base)
            κ.constArgs ((List.range κ.traitArgs.length).map (@TraitArg.clause TyApp)))
          [] (buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map TyApp.base) κ.constArgs
            ((List.range κ.traitArgs.length).map (@TraitArg.clause TyApp)) trIds rTraits'))
          γt (placeOffset (stackPlace id ba) off1) .bot =
          live_place_pts_uninit X86_64 pc.env (placeOffset (stackPlace id ba) off1) (.own 1) I.resolvedTy.ty := by
        rw [← evalTyAppPreds_ownPlace]; exact hf_bot γt (placeOffset (stackPlace id ba) off1)
      irevert Hf1; rw [hf1_eq]; iintro Hf1
      have hinb_f1 : alloc_info (T := X86_64) id .Stack ba szP alP ⊢@{IProp GF}
          live_place_inbounds X86_64 (placeOffset (stackPlace id ba) off1) sz0 := by
        iintro #Hi
        ihave #Hinb_p := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id .Stack ba szP alP $$ Hi
        have hfit : off1.raw + sz0.raw ≤ szP.raw := by
          obtain ⟨hf_wf, _⟩ := Ty.wf_tuple_none X86_64 pc.env.prog [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head (htup ▸ hwf)
          obtain ⟨_, fsz, fal, hfl, hfb⟩ := hf_wf (off1, I.resolvedTy.ty) (by simp)
          rw [hlay0] at hfl; cases hfl
          have hhead_al : head.headSizeAndAlign = (szP, alP) := by rw [htup] at hlayP; cases hlayP; rfl
          have hle_end : head.«end».raw ≤ szP.raw := by
            have h := Size.le_alignTo head.«end» head.align
            change head.«end».raw ≤ head.headSizeAndAlign.1.raw at h
            rw [hhead_al] at h; exact h
          dsimp only at hfb
          omega
        have hinb_off : live_place_inbounds (T := X86_64) (GF := GF)
            { ptr := { thin_pointer := { addr := ba, provenance := some (id, ()) }, metadata := none }, aligned := true } szP ⊢
            live_place_inbounds X86_64 (placeOffset (stackPlace id ba) off1) sz0 :=
          live_place_inbounds_offset (stackPlace id ba) szP off1 sz0 hfit
        iapply hinb_off
        iexact Hinb_p
      ihave #Hinb1 := hinb_f1 $$ Hinfo
      ihave Hacc1 := live_place_pts_uninit_to_ptr_inbounds_acc pc.env (placeOffset (stackPlace id ba) off1) (.own 1)
          I.resolvedTy.ty sz0 al0 hlay0 $$ [Hf1 Hinb1]
      · iframe Hf1 Hinb1
      icases Hacc1 with ⟨%dq_al, Hun1, Hpi1, Hclose1⟩
      have hsz0_nz : sz0.bytes ≠ 0 := by simp [Size.bytes]; exact hsz0_z
      have hsz0_bpos : 0 < sz0.bytes := by unfold Size.bytes; exact Int.ofNat_lt.mpr hsz0_pos
      have hpi_eq1 : ptr_inbounds_alive (GF := GF) X86_64 (placeOffset (stackPlace id ba) off1).ptr.thin_pointer sz0.bytes dq_al =
          iprop(∃ id1 kind1 base_addr1 alloc_sz1 alloc_al1,
            ⌜(placeOffset (stackPlace id ba) off1).ptr.thin_pointer.provenance = some (id1, ()) ∧
              0 ≤ (placeOffset (stackPlace id ba) off1).ptr.thin_pointer.addr - base_addr1 ∧
              ((placeOffset (stackPlace id ba) off1).ptr.thin_pointer.addr - base_addr1) + (sz0.bytes.natAbs : Int) ≤ alloc_sz1.bytes⌝ ∗
            alloc_info (T := X86_64) id1 kind1 base_addr1 alloc_sz1 alloc_al1 ∗
            alloc_alive (T := X86_64) id1 kind1 alloc_sz1 dq_al) := by
        unfold ptr_inbounds_alive; simp only [hsz0_nz, ↓reduceIte, hsz0_bpos]
      irevert Hpi1; rw [hpi_eq1]
      iintro ⟨%id1, %kind1, %ba1, %asz1, %aal1, ⟨%hprov1, %hge1, %hle1⟩, #Hinfo1, Halive1⟩
      have hid1 : id1 = id := by cases hprov1; rfl
      subst id1
      ihave %hagree1 := alloc_info_agree (T := X86_64) id .Stack kind1 ba ba1 szP asz1 alP aal1 $$ Hinfo Hinfo1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hagree1
      iexists dq_al
      isplitl [Halive1]
      · rw [hpi0_eq dq_al]
        iexists id, .Stack, ba, szP, alP
        isplitr
        · ipureintro
          refine ⟨rfl, ?_, ?_⟩
          · simp [stackPlace, ThinPointer.widen]
          · simp [stackPlace, ThinPointer.widen, Size.bytes]; exact hoff0_le
        isplitr; · iexact Hinfo
        iexact Halive1
      · iintro Hpi'
        irevert Hpi'; rw [hpi0_eq dq_al]
        iintro ⟨%id', %kind', %ba', %asz', %aal', ⟨%hprov', _, _⟩, #Hinfo', Halive'⟩
        have hid' : id' = id := by cases hprov'; rfl
        subst id'
        ihave %heq' := alloc_info_agree (T := X86_64) id .Stack kind' ba ba' szP asz' alP aal' $$ Hinfo Hinfo'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
        ihave Hf1' := Hclose1 $$ [Hun1] [Halive']
        · iexact Hun1
        · iexists id, .Stack, ba, szP, alP
          isplitr; · ipureintro; exact ⟨hprov1, hge1, hle1⟩
          isplitr; · iexact Hinfo
          iexact Halive'
        iexists id, allocOff
        isplitr; · (rw [hpm_eq]; iexact Hmeta)
        isplitl [Hf0 Hf1' Hfields2]
        · isplitl [Hf0]; · iexact Hf0
          isplitl [Hf1']; · iexact Hf1'
          iexact Hfields2
        · iexact Hgaps

private theorem borrows_inBounds_signed_le_ptrSize {x y : Int}
    (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hy : SpecInt.inBounds y .Signed (Target.ptrSize X86_64) = true) :
    SpecInt.inBounds x .Signed (Target.ptrSize X86_64) = true := by
  have hptr8 : Target.ptrSize X86_64 = ⟨8⟩ := rfl
  have hnz8 : (⟨8⟩ : Size).isZero = false := rfl
  rw [hptr8] at hy ⊢
  unfold SpecInt.inBounds SpecInt.bringInBounds at hy ⊢
  simp only [hnz8, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hy ⊢
  have hm : y.emod (Int.ofNat (2 ^ (8 * 8))) < Int.ofNat (2 ^ (8 * 8)) := by
    change y % Int.ofNat (2 ^ (8 * 8)) < Int.ofNat (2 ^ (8 * 8))
    exact Int.emod_lt_of_pos y (by decide : (0 : Int) < Int.ofNat (2 ^ (8 * 8)))
  by_cases hge : y.emod (Int.ofNat (2 ^ (8 * 8))) ≥ Int.ofNat (2 ^ (8 * 8 - 1))
  · simp only [hge, ↓reduceIte] at hy
    omega
  · simp only [hge, ↓reduceIte] at hy
    have hy_lt : y < Int.ofNat (2 ^ (8 * 8 - 1)) := by
      rw [hy]; exact Int.not_le.mp hge
    have hy_m : y < Int.ofNat (2 ^ (8 * 8)) :=
      Int.lt_trans hy_lt (Int.ofNat_lt.mpr (by decide))
    have hx_lt : x < Int.ofNat (2 ^ (8 * 8 - 1)) := Int.lt_of_le_of_lt hxy hy_lt
    have hx_m : x < Int.ofNat (2 ^ (8 * 8)) := Int.lt_of_le_of_lt hxy hy_m
    have hxh : Int.emod x (Int.ofNat (2 ^ (8 * 8))) = x := by
      change x % Int.ofNat (2 ^ (8 * 8)) = x; exact Int.emod_eq_of_lt hx0 hx_m
    have hnot : ¬ (x ≥ Int.ofNat (2 ^ (8 * 8 - 1))) := Int.not_le.mpr hx_lt
    change x = if x.emod (Int.ofNat (2 ^ (8 * 8))) ≥ Int.ofNat (2 ^ (8 * 8 - 1)) then
        x.emod (Int.ofNat (2 ^ (8 * 8))) - Int.ofNat (2 ^ (8 * 8))
      else x.emod (Int.ofNat (2 ^ (8 * 8)))
    rw [hxh]; simp only [hnot, ↓reduceIte]

private theorem borrows_inBounds_unsigned_le_ptrSize {x y : Int}
    (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hy : SpecInt.inBounds y .Unsigned (Target.ptrSize X86_64) = true) :
    SpecInt.inBounds x .Unsigned (Target.ptrSize X86_64) = true := by
  have hptr8 : Target.ptrSize X86_64 = ⟨8⟩ := rfl
  have hnz8 : (⟨8⟩ : Size).isZero = false := rfl
  rw [hptr8] at hy ⊢
  unfold SpecInt.inBounds SpecInt.bringInBounds at hy ⊢
  simp only [hnz8, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hy ⊢
  have hm : y.emod (Int.ofNat (2 ^ (8 * 8))) < Int.ofNat (2 ^ (8 * 8)) := by
    change y % Int.ofNat (2 ^ (8 * 8)) < Int.ofNat (2 ^ (8 * 8))
    exact Int.emod_lt_of_pos y (by decide : (0 : Int) < Int.ofNat (2 ^ (8 * 8)))
  have hym : y < Int.ofNat (2 ^ (8 * 8)) := hy ▸ hm
  have hxm : x < Int.ofNat (2 ^ (8 * 8)) := Int.lt_of_le_of_lt hxy hym
  exact Eq.symm (by change x % Int.ofNat (2 ^ (8 * 8)) = x; exact Int.emod_eq_of_lt hx0 hxm)

private theorem borrows_lplace_pairField_locOwn {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hFuel : BundleFuelStable X86_64 pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64))
    (hcur : self.curFrame = .ret fr)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o }) (hsem1 : sem.adtEnv 1 = none)
    {idP : PolyTyId} {trIds : List TraitRefId}
    (hgp : getPolyTy? pc.bundle idP = .ok (.Adt 1 [0] [] trIds))
    {I : SemTyInterp X86_64 GF pc} (hI0 : κ.tyArgs[0]? = some I)
    {rty0 rtyPair : ResolvedTy}
    (hres0 : κ.resolvePoly? 0 false = .ok rty0)
    (hresP : κ.resolvePoly? idP false = .ok rtyPair)
    {off0 off1 : Offset} {head : TupleHeadLayout} {rTraits' : List ResolvedTraitRef}
    (htup : rtyPair.ty = .Tuple [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head none)
    (hwf : rtyPair.ty.Wf X86_64 pc.env.prog)
    {sz0 szP : Size} {al0 alP : Align}
    (hlay0 : I.resolvedTy.ty.layout? X86_64 = some (.Sized sz0 al0))
    (hlayP : rtyPair.ty.layout? X86_64 = some (.Sized szP alP))
    (hszP_inb : SpecInt.inBounds szP.bytes .Signed (Target.ptrSize X86_64) = true)
    (hfr : I.resolvedTy.pointee.freeze = true → rtyPair.pointee.freeze = true)
    (hct : resolveConstsAndTraitsLocal X86_64 pc.bundle κ.monoEnv [] trIds 63 = .ok ([], rTraits'))
    (x : Nat) (id : AllocId) (ba : Address)
    (hba_inb : SpecInt.inBounds (ba + szP.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (hba_pos : 0 < ba)
    (hal_tup : tupleFieldsAligned X86_64 (stackPlace id ba) [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] = true)
    (i : Nat) {offi : Offset}
    (hsfi : ([(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] : List (Offset × _root_.MiniRust.Ty))[i]? = some (offi, I.resolvedTy.ty))
    (hoff_le : offi ≤ szP)
    {v0 v1 : LLBCVal}
    (hv0_ok : v0 ≠ .bot ∧ v0.hasOuterLoan = false ∧ v0.hasNoBot = true ∧ v0.hasNoOuterUnsafeCell = true ∧
      (I.resolvedTy.pointee.freeze = true ∨ v0.hasNoOuterAdt = true))
    (hv1_case : (v1 ≠ .bot ∧ v1.hasOuterLoan = false ∧ v1.hasNoBot = true ∧ v1.hasNoOuterUnsafeCell = true ∧
        (I.resolvedTy.pointee.freeze = true ∨ v1.hasNoOuterAdt = true)) ∨
      (v1 = .bot ∧ i = 0))
    (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) :
    localPlace X86_64 fr x id ba rtyPair.ty szP alP -∗
    locOwn (GF := GF) γf (.alloc id) idP (.tuple [v0, v1]) -∗
    (locOwn (GF := GF) γf (.alloc id) idP (.tuple [v0, v1]) -∗
      Φ (placeOffset (stackPlace id ba) offi) I.resolvedTy.ty) -∗
    LPlaceWP κ γt γf SpawnOblig TermPost tid ⊤ F F self (.Field (.Local ⟨mkName x⟩) (Int.ofNat i)) Φ := by
  unfold LPlaceWP
  iintro #Hloc Hown Hcont Hframe Hpool
  have hloc_eq : localPlace (GF := GF) X86_64 fr x id ba rtyPair.ty szP alP =
      iprop(⌜fr.func.locals.get ⟨mkName x⟩ = some rtyPair.ty ∧
          fr.locals.get ⟨mkName x⟩ = some { addr := ba, provenance := some (id, ()) }⌝ ∗
        alloc_info (T := X86_64) id .Stack ba szP alP) := by
    unfold localPlace; rfl
  ihave #Hloc_cp := Hloc
  irevert Hloc_cp; rw [hloc_eq]
  iintro ⟨⟨%hfty, %hget⟩, #Hinfo⟩
  iapply fupd_wpi
  imod LLBCFrame.loc_acc κ γt γf (.alloc id) idP (.tuple [v0, v1]) $$ Hown Hframe with ⟨Hcell, Hreframe⟩
  iapply wpi_fupd
  ihave Hhole0 := HasHolePlace_nil κ (TyApp.ofPoly κ idP) (stackPlace id ba) (.tuple [v0, v1])
  icases locCells_stack_hole_acc κ γt (id := id) (pty := idP) (v := .tuple [v0, v1])
      (baseAddr := ba) (sz₀ := szP) (al₀ := alP) $$ [] Hhole0 Hcell with ⟨HownPl, Hcell_back⟩
  · iexact Hinfo
  have hpi_acc : alloc_info (T := X86_64) id .Stack ba szP alP ∗
      (evalTyAppPreds κ (TyApp.ofPoly κ idP)).ownPlace γt (stackPlace id ba) (.tuple [v0, v1]) ⊢@{IProp GF}
      ∃ dq, ptr_inbounds_alive X86_64 (stackPlace id ba).ptr.thin_pointer offi.bytes dq ∗
        (ptr_inbounds_alive X86_64 (stackPlace id ba).ptr.thin_pointer offi.bytes dq -∗
          (evalTyAppPreds κ (TyApp.ofPoly κ idP)).ownPlace γt (stackPlace id ba) (.tuple [v0, v1])) := by
    rcases hv1_case with hv1_ok | ⟨rfl, rfl⟩
    · iintro ⟨#Hinfo, Hp⟩
      have hinb_p : alloc_info (T := X86_64) id .Stack ba szP alP ⊢@{IProp GF}
          live_place_inbounds X86_64 (stackPlace id ba) szP :=
        live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id .Stack ba szP alP
      ihave #Hinb_p := hinb_p $$ Hinfo
      have hresP_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ idP) false 64 = .ok rtyPair :=
        (TyApp.resolve?_ofPoly pc κ idP false 64).trans hresP
      have htrP : TyApp.TraitRefsWf X86_64 pc.env.prog (TyApp.ofPoly κ idP) :=
        TyApp.traitRefsWf_ofPoly κ idP
      have hncP : TyAppNoCycleStubs (TyApp.ofPoly κ idP) :=
        tyAppNoCycleStubs_ofPoly κ idP
      have hnobot : (LLBCVal.tuple [v0, v1]).hasNoBot = true := by
        simp [LLBCVal.hasNoBot, hv0_ok.2.2.1, hv1_ok.2.2.1]
      have hno : (LLBCVal.tuple [v0, v1]).hasOuterLoan = false := by
        simp [LLBCVal.hasOuterLoan, hv0_ok.2.1, hv1_ok.2.1]
      have huc : (LLBCVal.tuple [v0, v1]).hasNoOuterUnsafeCell = true := by
        simp [LLBCVal.hasNoOuterUnsafeCell, hv0_ok.2.2.2.1, hv1_ok.2.2.2.1]
      have hadt_v : rtyPair.pointee.freeze = true ∨ (LLBCVal.tuple [v0, v1]).hasNoOuterAdt = true := by
        rcases hv0_ok.2.2.2.2 with hfr0 | hna0
        · exact Or.inl (hfr hfr0)
        · rcases hv1_ok.2.2.2.2 with hfr1 | hna1
          · exact Or.inl (hfr hfr1)
          · simp [LLBCVal.hasNoOuterAdt, hna0, hna1]
      icases ownPlace_ptr_inbounds_alive_acc hFuel hSemWf κ htrP hncP hresP_app hlayP γt (stackPlace id ba)
          (.tuple [v0, v1]) hno hnobot huc hadt_v $$ Hinb_p Hp with ⟨%dq, Hpi_full, Hpi_back⟩
      have hoff_nn : 0 ≤ offi.bytes := Int.natCast_nonneg _
      have hoff_le_b : offi.bytes ≤ szP.bytes := by unfold Size.bytes; exact Int.ofNat_le.mpr hoff_le
      icases ptr_inbounds_alive_shrink (stackPlace id ba).ptr.thin_pointer offi.bytes szP.bytes dq hoff_nn hoff_le_b $$ Hpi_full with
        ⟨Hpi_off, Hshrink_back⟩
      iexists dq
      isplitl [Hpi_off]; · iexact Hpi_off
      iintro Hpi_off'
      ihave Hpi_full' := Hshrink_back $$ Hpi_off'
      iapply Hpi_back $$ Hpi_full'
    · cases hsfi
      iintro ⟨#Hinfo, Hp⟩
      have hown_rw : ownValPlace κ γt (stackPlace id ba) idP (.tuple [v0, .bot]) =
          (evalTyAppPreds κ (TyApp.ofPoly κ idP)).ownPlace γt (stackPlace id ba) (.tuple [v0, .bot]) := by
        unfold ownValPlace; rw [evalTyAppPreds_ownPlace]
      irevert Hp
      rw [← hown_rw]
      iintro Hp
      ihave Hres := (borrows_pair_f0_bot_inbounds_acc κ hbundle hsem1 hgp hI0 hres0 hresP htup hwf hlay0 hlayP hct γt id ba
        hal_tup hoff_le v0) $$ Hinfo Hp
      irevert Hres
      rw [hown_rw]
      iintro Hres
      iexact Hres
  icases hpi_acc $$ [HownPl] with ⟨%dq, Hpi, Hpi_back⟩
  · isplitl []
    · iexact Hinfo
    · iexact HownPl
  iapply (iwp_evalPlace_field SpawnOblig TermPost tid (Ms := ⊤) self pc.env (.Local ⟨mkName x⟩) (Int.ofNat i)
    (fun ((p, mty), th1) => iprop(|={⊤}=> ⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F ∗ Φ p mty))
    iprop(NaPool γt F ∗
      (∀ v', locCells κ γt (.alloc id) { pty := idP, val := v' } ==∗ LLBCFrame κ γt γf ∗ locOwn (GF := GF) γf (.alloc id) idP v') ∗
      (∀ u v_new, ⌜setHole (.tuple [v0, v1]) [] u = some v_new⌝ -∗
        (evalTyAppPreds κ (TyApp.ofPoly κ idP)).ownPlace γt (stackPlace id ba) u -∗
        locCells κ γt (.alloc id) { pty := idP, val := v_new }) ∗
      (ptr_inbounds_alive X86_64 (stackPlace id ba).ptr.thin_pointer offi.bytes dq -∗
        (evalTyAppPreds κ (TyApp.ofPoly κ idP)).ownPlace γt (stackPlace id ba) (.tuple [v0, v1])) ∗
      ptr_inbounds_alive X86_64 (stackPlace id ba).ptr.thin_pointer offi.bytes dq ∗
      (locOwn (GF := GF) γf (.alloc id) idP (.tuple [v0, v1]) -∗
        Φ (placeOffset (stackPlace id ba) offi) I.resolvedTy.ty)))
  · iintro ⟨Hp, Href, Hcb, Hpb, Hpi_in, Hc⟩
    ihave HlocWp := (iwp_evalPlace_local SpawnOblig NoErrPost tid (Ms := ⊤) self pc.env ⟨mkName x⟩ fr rtyPair.ty
      ⟨ba, some (id, ())⟩ hcur hfty hget) $$ []
    · itrivial
    iapply wpi_wand $$ HlocWp [Href Hcb Hpb Hpi_in Hc Hp]
    iintro %res %hres
    subst hres
    iexists [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)], head, none, offi, I.resolvedTy.ty,
      (.Sized szP alP), szP, (.Sized sz0 al0), dq
    isplitr
    · ipureintro
      have hi_lt : i < 2 := by
        rcases i with _ | _ | k
        · omega
        · omega
        · simp at hsfi
      have hidxM : SpecList.indexAtM [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] (Int.ofNat i) =
          .ret (offi, I.resolvedTy.ty) := by
        rcases i with _ | _ | k
        · cases hsfi; rfl
        · cases hsfi; rfl
        · simp at hsfi
      have hinb_off : SpecInt.inBounds offi.bytes .Signed (Target.ptrSize X86_64) = true := by
        have hle : offi.bytes ≤ szP.bytes := by unfold Size.bytes; exact Int.ofNat_le.mpr hoff_le
        have hnn : 0 ≤ offi.bytes := Int.natCast_nonneg _
        exact borrows_inBounds_signed_le_ptrSize hnn hle hszP_inb
      have hinb_sum : SpecInt.inBounds (ba + offi.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
        have hle : offi.bytes ≤ szP.bytes := by unfold Size.bytes; exact Int.ofNat_le.mpr hoff_le
        have hle' : ba + offi.bytes ≤ ba + szP.bytes := Int.add_le_add_left hle ba
        have hnn : 0 ≤ ba + offi.bytes := Int.add_nonneg (Int.le_of_lt hba_pos) (Int.natCast_nonneg _)
        exact borrows_inBounds_unsigned_le_ptrSize hnn hle' hba_inb
      exact ⟨htup, Int.natCast_nonneg i, Int.ofNat_lt.mpr hi_lt, hidxM,
        Ty.layout_eq_ret_of_layout? X86_64 rtyPair.ty (.Sized szP alP) hlayP, rfl, hoff_le,
        Ty.layout_eq_ret_of_layout? X86_64 I.resolvedTy.ty (.Sized sz0 al0) hlay0,
        hinb_off, hinb_sum⟩
    isplitl [Hpi_in]
    · irevert Hpi_in
      dsimp only [stackPlace]
      iintro Hpi_in
      iexact Hpi_in
    iintro Hpi_out
    have hns_f : (!LayoutStrategy.isSized (LayoutStrategy.Sized sz0 al0)) = false := rfl
    simp only [hns_f, Bool.false_eq_true, ↓reduceIte]
    irevert Hpb Hc
    dsimp only [stackPlace, placeOffset]
    iintro Hpb Hc
    ihave HownPl' := Hpb $$ Hpi_out
    ihave Hcell' := Hcb $$ %(.tuple [v0, v1]) %(.tuple [v0, v1]) [] HownPl'
    · ipureintro; rfl
    imod Href $$ Hcell' with ⟨Hframe', Hown'⟩
    imodintro
    isplitr; · ipureintro; trivial
    iframe Hframe' Hp
    iapply Hc $$ Hown'
  · imodintro; iframe Hpool Hreframe Hcell_back Hpi_back Hpi Hcont

private theorem borrows_step_move_pairField_to_local {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    (hFuel : BundleFuelStable X86_64 pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    (hkrate : ctx.krate = borrowsCrate) (hptr : ctx.ptrSize = 8)
    (hsem1 : sem.adtEnv 1 = none)
    {I : SemTyInterp X86_64 GF pc} (hI0 : ctx.κ.tyArgs[0]? = some I)
    {rty0 rty8 : ResolvedTy}
    (hres0 : ctx.κ.resolvePoly? 0 false = .ok rty0)
    (hres8 : ctx.κ.resolvePoly? 8 false = .ok rty8)
    {off0 off1 : Offset} {head : TupleHeadLayout} {rTraits' : List ResolvedTraitRef}
    (htup : rty8.ty = .Tuple [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head none)
    (hwf8 : rty8.ty.Wf X86_64 pc.env.prog)
    {sz0 sz8 : Size} {al0 al8 : Align}
    (hlay0 : I.resolvedTy.ty.layout? X86_64 = some (.Sized sz0 al0))
    (hlay8 : rty8.ty.layout? X86_64 = some (.Sized sz8 al8))
    (hsz8_inb : SpecInt.inBounds sz8.bytes .Signed (Target.ptrSize X86_64) = true)
    (hfr8 : rty8.pointee.freeze = true)
    (hct8 : resolveConstsAndTraitsLocal X86_64 pc.bundle ctx.κ.monoEnv [] [5, 6] 63 = .ok ([], rTraits'))
    (hfree : I.resolvedTy.pointee.freeze = true)
    (hnsp0 : I.resolvedTy.ty.hasNoSafePtrs = true)
    (dst : Nat) (i : Nat) {offi : Offset}
    (hi : i = 0 ∨ i = 1)
    (hsfi : ([(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] : List (Offset × _root_.MiniRust.Ty))[i]? = some (offi, I.resolvedTy.ty))
    (hoff_le : offi ≤ sz8)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.Assign
      { kind := .Local dst, ty := .TypeVar { depth := 0, id := 0 } }
      (.Use (.Move { kind := .Projection { kind := .Local 1, ty := .Adt llbcPairByValRef } (.Field none i), ty := .TypeVar { depth := 0, id := 0 } }) true) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hst_fr : st.th.curFrame = .ret fr)
    (idDst : AllocId) (baDst : Address)
    (id1 : AllocId) (ba1 : Address)
    (hba1_inb : SpecInt.inBounds (ba1 + sz8.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (hba1_pos : 0 < ba1)
    (hal_tup1 : tupleFieldsAligned X86_64 (stackPlace id1 ba1) [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] = true)
    {v0 v1 vi : LLBCVal} {v_loc' : LLBCVal}
    (hvi : ([v0, v1] : List LLBCVal)[i]? = some vi)
    (hset : setHole (.tuple [v0, v1]) [.field i] .bot = some v_loc')
    (hv0_ok : v0 ≠ .bot ∧ v0.hasOuterLoan = false ∧ v0.hasNoBot = true ∧ v0.hasNoOuterUnsafeCell = true ∧
      (I.resolvedTy.pointee.freeze = true ∨ v0.hasNoOuterAdt = true))
    (hv1_case : (v1 ≠ .bot ∧ v1.hasOuterLoan = false ∧ v1.hasNoBot = true ∧ v1.hasNoOuterUnsafeCell = true ∧
        (I.resolvedTy.pointee.freeze = true ∨ v1.hasNoOuterAdt = true)) ∨
      (v1 = .bot ∧ i = 0))
    (hvi_ok : vi ≠ .bot ∧ vi.hasOuterLoan = false ∧ vi.hasNoBot = true ∧ vi.hasNoOuterUnsafeCell = true ∧
      (I.resolvedTy.pointee.freeze = true ∨ vi.hasNoOuterAdt = true))
    (hpts_sz0 : I.resolvedTy.pointee.layout = .Sized sz0 al0) :
    localPlace X86_64 fr dst idDst baDst I.resolvedTy.ty sz0 al0 -∗
    localPlace X86_64 fr 1 id1 ba1 rty8.ty sz8 al8 -∗
    locOwn (GF := GF) ci.γf (.alloc idDst) 0 .bot -∗
    locOwn (GF := GF) ci.γf (.alloc id1) 8 (.tuple [v0, v1]) -∗
    (locOwn (GF := GF) ci.γf (.alloc idDst) 0 vi -∗
      locOwn (GF := GF) ci.γf (.alloc id1) 8 v_loc' -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
    LAstWP ctx ci TermPost F (.Assign
      { kind := .Local dst, ty := .TypeVar { depth := 0, id := 0 } }
      (.Use (.Move { kind := .Projection { kind := .Local 1, ty := .Adt llbcPairByValRef } (.Field none i), ty := .TypeVar { depth := 0, id := 0 } }) true) :: rest) post st := by
  iintro #HlpDst #Hlp1 HownDst Hown1 Hcont
  have hgp8 : getPolyTy? pc.bundle 8 = .ok (.Adt 1 [0] [] [5, 6]) := by
    rw [hbundle]; rfl
  have hnot_box : (∀ op, MiniRust.LLBC.Rvalue.Use (.Move { kind := .Projection { kind := .Local 1, ty := .Adt llbcPairByValRef } (.Field none i), ty := .TypeVar { depth := 0, id := 0 } }) true ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate (.TypeVar { depth := 0, id := 0 }) = false ∨
        ∀ ref ptrOp extraOps, MiniRust.LLBC.Rvalue.Use (.Move { kind := .Projection { kind := .Local 1, ty := .Adt llbcPairByValRef } (.Field none i), ty := .TypeVar { depth := 0, id := 0 } }) true ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)) := by
    refine ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩
  let Q_res : PolyPlaceExpr → IProp GF := fun _ =>
    iprop(locOwn (GF := GF) ci.γf (.alloc idDst) 0 vi ∗
      locOwn (GF := GF) ci.γf (.alloc id1) 8 v_loc' ∗
      (locOwn (GF := GF) ci.γf (.alloc idDst) 0 vi -∗
        locOwn (GF := GF) ci.γf (.alloc id1) 8 v_loc' -∗
        ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))
  iapply (last_assign_simple' hnot_box Q_res)
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  rw [hkrate, hptr, hbundle] at hplD hrlR
  have hmD_eq : mD = .Local dst := borrows_placeLowers_local hplD
  subst hmD_eq
  have hmmD_eq : mmD = .Local ⟨mkName dst⟩ := by cases hpiD; rfl
  subst hmmD_eq
  have hnn : isNonNullTy borrowsCrate (.Adt llbcPairByValRef) = false := rfl
  have hnb : isLoweredBoxTy borrowsCrate (.Adt llbcPairByValRef) = false := rfl
  have hnd : isDynMetadataTy borrowsCrate (.Adt llbcPairByValRef) = false := rfl
  have hmR_eq : mR = .Load (.Field (.Local 1) i) := borrows_opLowers_moveFieldLocal hi hnn hnb hnd hrlR
  subst hmR_eq
  have hmmR_eq : mmR = .Load (.Field (.Local ⟨mkName 1⟩) (Int.ofNat i)) := by
    cases hviR with
    | load _ mmP hplP =>
      cases hplP with
      | field _ _ _ hroot =>
        cases hroot; rfl
  subst hmmR_eq
  have hloc1_eq : localPlace (GF := GF) X86_64 fr 1 id1 ba1 rty8.ty sz8 al8 =
      iprop(⌜fr.func.locals.get ⟨mkName 1⟩ = some rty8.ty ∧
          fr.locals.get ⟨mkName 1⟩ = some { addr := ba1, provenance := some (id1, ()) }⌝ ∗
        alloc_info (T := X86_64) id1 .Stack ba1 sz8 al8) := by
    unfold localPlace; rfl
  ihave #Hlp1_cp := Hlp1
  irevert Hlp1_cp; rw [hloc1_eq]
  iintro ⟨_, #Hinfo1⟩
  have ⟨hf_res, _, _, hf_conc, hf_na⟩ := borrows_pair_fieldApp_eq ctx.κ hbundle hI0 hres0 hct8
  obtain ⟨rtyF, hresF, hrF_ty, hrF_pt⟩ := hf_res
  have hlocDst_eq : localPlace (GF := GF) X86_64 fr dst idDst baDst I.resolvedTy.ty sz0 al0 =
      iprop(⌜fr.func.locals.get ⟨mkName dst⟩ = some I.resolvedTy.ty ∧
          fr.locals.get ⟨mkName dst⟩ = some { addr := baDst, provenance := some (idDst, ()) }⌝ ∗
        alloc_info (T := X86_64) idDst .Stack baDst sz0 al0) := by
    unfold localPlace; rfl
  ihave #HlpDst_cp := HlpDst
  irevert HlpDst_cp; rw [hlocDst_eq]
  iintro ⟨⟨%hftyDst, %hgetDst⟩, #HinfoDst⟩
  let Φ_val : MrValue → _root_.MiniRust.Ty → IProp GF := fun mv ty' =>
    iprop(⌜ty' = I.resolvedTy.ty⌝ ∗
      locOwn (GF := GF) ci.γf (.alloc id1) 8 v_loc' ∗
      I.concretizes vi mv ∗
      I.ownNoAddr ci.γt vi)
  have htrF : TyApp.TraitRefsWf X86_64 pc.env.prog
      (TyApp.poly 0 (mkAdtSubApps pc.bundle borrowsPairAdtDecl [0]
        ((List.range ctx.κ.tyArgs.length).map TyApp.base) ctx.κ.constArgs
        ((List.range ctx.κ.traitArgs.length).map (@TraitArg.clause TyApp))) []
        (buildTraitArgs pc.bundle ((List.range ctx.κ.tyArgs.length).map TyApp.base) ctx.κ.constArgs
          ((List.range ctx.κ.traitArgs.length).map (@TraitArg.clause TyApp)) [5, 6] rTraits')) := by
    have hty_b : ∀ t ∈ ((List.range ctx.κ.tyArgs.length).map TyApp.base), TyApp.TraitRefsWf X86_64 pc.env.prog t := by
      intro t ht; simp only [List.mem_map] at ht; rcases ht with ⟨k, _, rfl⟩; trivial
    have htr_c : ∀ ta ∈ ((List.range ctx.κ.traitArgs.length).map (@TraitArg.clause TyApp)),
        TyApp.TraitRefsWf.TraitRefsWfTraitArg X86_64 pc.env.prog ta := by
      intro ta hta; simp only [List.mem_map] at hta; rcases hta with ⟨k, _, rfl⟩; trivial
    have hwf_nt : TyApp.TraitRefsWf X86_64 pc.env.prog
        (TyApp.polyNoTrees 0 ((List.range ctx.κ.tyArgs.length).map TyApp.base) ctx.κ.constArgs
          ((List.range ctx.κ.traitArgs.length).map (@TraitArg.clause TyApp))) := by
      refine ⟨?_, ?_⟩
      · rw [TyApp.traitRefsWfList_iff_all]; exact hty_b
      · rw [TyApp.traitRefsWfTraitArgs_iff_all]; exact htr_c
    have htr_sub : TyApp.TraitRefsWf.TraitRefsWfList X86_64 pc.env.prog
        (mkAdtSubApps pc.bundle borrowsPairAdtDecl [0]
          ((List.range ctx.κ.tyArgs.length).map TyApp.base) ctx.κ.constArgs
          ((List.range ctx.κ.traitArgs.length).map (@TraitArg.clause TyApp))) := by
      have hpo_f : pc.bundle.hasPointeeOnly = false := by rw [hbundle]; exact borrows_hasPointeeOnly_false o
      have hadt_bv : adtUsesTypeVarByValue pc.bundle borrowsPairAdtDecl 0 = true := by
        rw [hbundle]; rfl
      simp only [mkAdtSubApps, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
        hpo_f, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, TyApp.polyWith,
        TyApp.TraitRefsWf.TraitRefsWfList]
      exact ⟨hwf_nt, trivial⟩
    have hrt_wf : ∀ tr ∈ rTraits', LLBC.Poly.ResolvedTraitRefWf X86_64 pc.env.prog tr :=
      resolveConstsAndTraitsLocal_traitsWf _ ctx.κ.monoEnvWf [] [5, 6] [] rTraits' hct8
    refine ⟨htr_sub, ?_⟩
    rw [TyApp.traitRefsWfTraitArgs_iff_all]
    exact buildTraitArgs_traitRefsWf hty_b htr_c hrt_wf
  have hplace_move :
      localPlace (GF := GF) X86_64 fr 1 id1 ba1 rty8.ty sz8 al8 ∗
        locOwn (GF := GF) ci.γf (.alloc id1) 8 (.tuple [v0, v1]) ⊢@{IProp GF}
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.Field (.Local ⟨mkName 1⟩) (Int.ofNat i))
        (fun p' ty' => iprop(∃ id pty v ba sz₀ al₀ hole t' rty' v_sub,
          ⌜ty' = rty'.ty ∧
            TyApp.TraitRefsWf X86_64 pc.env.prog t' ∧
            TyApp.resolve? X86_64 pc ctx.κ t' false 64 = .ok rty' ∧
            rty'.ty.Wf X86_64 pc.env.prog ∧
            rty'.ty.hasNoSafePtrs = true ∧
            v_sub.hasOuterLoan = false ∧
            v_sub.hasNoBot = true ∧
            v_sub.hasNoOuterUnsafeCell = true ∧
            rty'.pointee.layout.isSized = true ∧
            (rty'.pointee.freeze = true ∨ v_sub.hasNoOuterAdt = true)⌝ ∗
          alloc_info (T := X86_64) id .Stack ba sz₀ al₀ ∗
          HasHolePlace ctx.κ (TyApp.ofPoly ctx.κ pty) (stackPlace id ba) v hole t' p' v_sub ∗
          locOwn (GF := GF) ci.γf (.alloc id) pty v ∗
          (∀ (mv : MrValue) (v' : LLBCVal),
            ⌜setHole v hole .bot = some v'⌝ -∗
            locOwn (GF := GF) ci.γf (.alloc id) pty v' -∗
            concretizesApp ctx.κ t' v_sub mv 64 -∗
            (evalTyAppPreds ctx.κ t').ownNoAddr ci.γt v_sub -∗
            Φ_val mv rty'.ty))) := by
    iintro ⟨#Hlp1', Hown1'⟩
    ihave #Hlp1'_cp := Hlp1'
    irevert Hlp1'_cp; rw [hloc1_eq]
    iintro ⟨_, #Hinfo1'⟩
    ihave Hlp1_wp := borrows_lplace_pairField_locOwn hFuel hSemWf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      (F := F) st.th fr hst_fr hbundle hsem1 hgp8 hI0 hres0 hres8 htup hwf8 hlay0 hlay8 hsz8_inb (fun _ => hfr8) hct8 1 id1 ba1
      hba1_inb hba1_pos hal_tup1 i hsfi hoff_le hv0_ok hv1_case
      (fun pField tyField => iprop(⌜pField = placeOffset (stackPlace id1 ba1) offi ∧ tyField = I.resolvedTy.ty⌝ ∗
        locOwn (GF := GF) ci.γf (.alloc id1) 8 (.tuple [v0, v1]))) $$ [] Hown1' []
    · unfold localPlace; iexact Hlp1'
    · iintro Hown1''
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      iexact Hown1''
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hlp1_wp
    iintro %pField %tyField ⟨⟨%hpF, %htyF⟩, Hown1_res⟩
    subst hpF htyF
    iexists id1, 8, (.tuple [v0, v1]), ba1, sz8, al8, [.field i], _, rtyF, vi
    have hwfF : rtyF.ty.Wf X86_64 pc.env.prog := by rw [hrF_ty]; exact I.tyWf.1
    have hnspF : rtyF.ty.hasNoSafePtrs = true := by rw [hrF_ty]; exact hnsp0
    have hptF_sz : rtyF.pointee.layout.isSized = true := by rw [hrF_pt, hpts_sz0]; rfl
    have hptF_fr : rtyF.pointee.freeze = true ∨ vi.hasNoOuterAdt = true := Or.inl (by rw [hrF_pt]; exact hfree)
    isplitr
    · ipureintro
      exact ⟨hrF_ty.symm, htrF, hresF, hwfF, hnspF, hvi_ok.2.1, hvi_ok.2.2.1, hvi_ok.2.2.2.1, hptF_sz, hptF_fr⟩
    isplitr; · iexact Hinfo1'
    isplitr
    · iapply (borrows_pair_hasHolePlace_field ctx.κ hbundle hsem1 hgp8 hI0 hres8 htup hct8 (stackPlace id1 ba1) hal_tup1 v0 v1 i hsfi hvi)
    isplitl [Hown1_res]; · iexact Hown1_res
    iintro %mv %v' %hset' Hown1' Hconc Hna
    have hv'_eq : v' = v_loc' := by rw [hset] at hset'; cases hset'; rfl
    subst hv'_eq
    have hconc_f := hf_conc 64 vi mv (by omega)
    have hna_f := hf_na ci.γt hvi_ok.1 hvi_ok.2.1
    irevert Hconc Hna
    rw [hconc_f, hna_f]
    iintro Hconc_I Hna_I
    dsimp only [Φ_val]
    rw [hrF_ty]
    isplitr; · ipureintro; rfl
    iframe Hown1' Hconc_I Hna_I
  ihave Hval_wp := lval_move_noSafePtrs_hole hFuel hSemWf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (F₁ := F) (F₂ := F) st.th (.Field (.Local ⟨mkName 1⟩) (Int.ofNat i)) Φ_val _ hplace_move $$ [Hown1]
  · isplitr; · (unfold localPlace; iexact Hlp1)
    iexact Hown1
  have hret_flag : (rvalueNeedsRetag (MiniRust.LLBC.Rvalue.Use (.Move { kind := .Projection { kind := .Local 1, ty := .Adt llbcPairByValRef } (.Field none i), ty := .TypeVar { depth := 0, id := 0 } }) true) &&
      !tyDefinitelyNoRetag ctx.krate (.TypeVar { depth := 0, id := 0 })) = true := by
    rw [hkrate]; rfl
  rw [hret_flag]
  simp only [↓reduceIte]
  let P_st : IProp GF := iprop(localPlace (GF := GF) X86_64 fr dst idDst baDst I.resolvedTy.ty sz0 al0 ∗
    locOwn (GF := GF) ci.γf (.alloc idDst) 0 .bot ∗
    LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
      (.Load (.Field (.Local ⟨mkName 1⟩) (Int.ofNat i))) Φ_val ∗
    (locOwn (GF := GF) ci.γf (.alloc idDst) 0 vi -∗
      locOwn (GF := GF) ci.γf (.alloc id1) 8 v_loc' -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))
  have hst_ent : P_st ⊢@{IProp GF}
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.Local ⟨mkName dst⟩)
        (fun p_dst ty_dst =>
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
            (.Load (.Field (.Local ⟨mkName 1⟩) (Int.ofNat i)))
            (fun mv_src ty_src => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_dst rty_dst v_new,
              ⌜ty_dst = rty_dst.ty ∧
                ty_dst = ty_src ∧
                Target.WidePtrWf X86_64 ∧
                TyApp.TraitRefsWf X86_64 pc.env.prog t_dst ∧
                TyApp.resolve? X86_64 pc ctx.κ t_dst false 64 = .ok rty_dst ∧
                rty_dst.ty.Wf X86_64 pc.env.prog ∧
                v_new.hasOuterLoan = false ∧
                v_new.hasNoBot = true ∧
                v_new.hasNoOuterUnsafeCell = true ∧
                rty_dst.pointee.layout.isSized = true ∧
                (rty_dst.pointee.freeze = true ∨ v_new.hasNoOuterAdt = true)⌝ ∗
              alloc_info (T := X86_64) id .Stack ba sz₀ al₀ ∗
              HasHolePlace ctx.κ (TyApp.ofPoly ctx.κ pty) (stackPlace id ba) v_loc hole t_dst p_dst .bot ∗
              locOwn (GF := GF) ci.γf (.alloc id) pty v_loc ∗
              concretizesApp ctx.κ t_dst v_new mv_src 64 ∗
              (evalTyAppPreds ctx.κ t_dst).ownNoAddr ci.γt v_new ∗
              (∀ v_loc' : LLBCVal,
                ⌜setHole v_loc hole v_new = some v_loc'⌝ -∗
                locOwn (GF := GF) ci.γf (.alloc id) pty v_loc' -∗
                (⌜st.th = st.th⌝ ∗ Q_res (.Local dst)))))) := by
    iintro ⟨#HlpDst_in, HoD, Hval_wp_in, Hc⟩
    ihave Hlp_wp_in := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      (E := ⊤) (F := F) st.th fr dst idDst baDst I.resolvedTy.ty sz0 al0 hst_fr $$ HlpDst_in
    ihave #HlpDst_cp2 := HlpDst_in
    irevert HlpDst_cp2; rw [hlocDst_eq]; iintro ⟨_, #HinfoDst_in⟩
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HoD Hval_wp_in Hc] Hlp_wp_in
    iintro %pDst %tyDst ⟨%hpDst, %htyDst⟩
    subst hpDst htyDst
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HoD Hc] Hval_wp_in
    iintro %mv %ty_mv ⟨%hty_eq, Hown1', Hconc_I, Hna_I⟩
    subst hty_eq
    iexists idDst, 0, .bot, baDst, sz0, al0, [], (TyApp.ofPoly ctx.κ 0), rty0, vi
    have htr0 : TyApp.TraitRefsWf X86_64 pc.env.prog (TyApp.ofPoly ctx.κ 0) :=
      TyApp.traitRefsWf_ofPoly ctx.κ 0
    have hres0_app : TyApp.resolve? X86_64 pc ctx.κ (TyApp.ofPoly ctx.κ 0) false 64 = .ok rty0 :=
      (TyApp.resolve?_ofPoly pc ctx.κ 0 false 64).trans hres0
    have hr0_eq := borrows_resolve_var0 ctx.κ hbundle hI0 hres0
    have hwf0_rty : rty0.ty.Wf X86_64 pc.env.prog := by rw [hr0_eq.1]; exact I.tyWf.1
    have hpt0_sz : rty0.pointee.layout.isSized = true := by rw [hr0_eq.2, hpts_sz0]; rfl
    have hpt0_fr : rty0.pointee.freeze = true ∨ vi.hasNoOuterAdt = true := Or.inl (by rw [hr0_eq.2]; exact hfree)
    isplitr
    · ipureintro
      exact ⟨hr0_eq.1.symm, rfl, borrows_widePtrWf, htr0, hres0_app, hwf0_rty,
        hvi_ok.2.1, hvi_ok.2.2.1, hvi_ok.2.2.2.1, hpt0_sz, hpt0_fr⟩
    isplitr; · iexact HinfoDst_in
    isplitr; · iapply HasHolePlace_nil
    isplitl [HoD]; · iexact HoD
    isplitl [Hconc_I]
    · rw [show concretizesApp ctx.κ (TyApp.ofPoly ctx.κ 0) vi mv 64 = concretizesPoly ctx.κ 0 vi mv from rfl,
        borrows_var0_concretizes ctx.κ hbundle hI0 hres0 vi mv]
      iexact Hconc_I
    isplitl [Hna_I]
    · rw [borrows_var0_evalOwnNoAddr ctx.κ hbundle hI0 hres0 ci.γt hvi_ok.1 hvi_ok.2.1]
      iexact Hna_I
    iintro %v_locDst' %hset_dst HownDst'
    have hv_dst_eq : v_locDst' = vi := by cases hset_dst; rfl
    subst hv_dst_eq
    isplitr; · ipureintro; rfl
    dsimp only [Q_res]
    iframe HownDst' Hown1' Hc
  ihave Hst_assign := lstmt_assign_loc_uninit_hole hFuel hSemWf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      (F₁ := F) (F₂ := F) (F₃ := F) st.th (.Local ⟨mkName dst⟩) (.Load (.Field (.Local ⟨mkName 1⟩) (Int.ofNat i)))
      (fun th1 => iprop(⌜th1 = st.th⌝ ∗ Q_res (.Local dst))) P_st hst_ent $$ [HownDst Hval_wp Hcont]
  · dsimp only [P_st]
    isplitr
    · unfold localPlace; isplitr; · ipureintro; exact ⟨hftyDst, hgetDst⟩
      iexact HinfoDst
    iframe HownDst Hval_wp Hcont
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid (F₁ := F) (F₂ := F)) $$ [] Hst_assign
  iintro %th1 ⟨%hth1, HoD, Ho1, Hc⟩
  subst hth1
  isplitr; · ipureintro; rfl
  isplitl [HoD Ho1 Hc]
  · dsimp only [Q_res]; iframe HoD Ho1 Hc
  · isplit
    · iintro %mmDestV %thV %⟨hpiV, hsameV⟩ ⟨HoD, Ho1, Hc⟩
      have hmmDV_eq : mmDestV = .Local ⟨mkName dst⟩ := by cases hpiV; rfl
      subst hmmDV_eq
      rcases hsameV with ⟨cV, f1V, f2V, uV, h1V, h2V, hfnV, hlocV, _⟩
      rw [h1V, Thread.curFrame_append_singleton] at hst_fr; cases hst_fr
      have hcurV : thV.curFrame = .ret f2V := by rw [h2V, Thread.curFrame_append_singleton]
      have hftyV : f2V.func.locals.get ⟨mkName dst⟩ = some I.resolvedTy.ty := by rw [hfnV]; exact hftyDst
      have hgetV : f2V.locals.get ⟨mkName dst⟩ = some { addr := baDst, provenance := some (idDst, ()) } := by
        rw [hlocV]; exact hgetDst
      have hres0_app : TyApp.resolve? X86_64 pc ctx.κ (TyApp.ofPoly ctx.κ 0) false 64 = .ok rty0 :=
        (TyApp.resolve?_ofPoly pc ctx.κ 0 false 64).trans hres0
      have hr0_eq := borrows_resolve_var0 ctx.κ hbundle hI0 hres0
      have htr0 : TyApp.TraitRefsWf X86_64 pc.env.prog (TyApp.ofPoly ctx.κ 0) :=
        TyApp.traitRefsWf_ofPoly ctx.κ 0
      have hnc0 : TyAppNoCycleStubs (TyApp.ofPoly ctx.κ 0) :=
        tyAppNoCycleStubs_ofPoly ctx.κ 0
      have hsz0_rty : rty0.pointee.layout.isSized = true := by rw [hr0_eq.2, hpts_sz0]; rfl
      have hadt_vi : rty0.pointee.freeze = true ∨ vi.hasNoOuterAdt = true := Or.inl (by rw [hr0_eq.2]; exact hfree)
      have hiff0 := evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf ctx.κ htr0 hnc0 hres0_app hsz0_rty
        ci.γt (stackPlace idDst baDst) vi hvi_ok.2.1 hvi_ok.2.2.1 hvi_ok.2.2.2.1 hadt_vi
      have hstkV : ∃ init frame, thV.stack = init ++ [frame] := ⟨cV, f2V, congrArg Thread.stack h2V⟩
      unfold LStmtWP
      iintro Hframe Hpool
      iapply (wpi_fupd _).mpr
      iapply (iwp_evalStatement_validate_live (threadWP pc.env TermPost) NoErrPost ci.tid thV pc.env
        (.Local ⟨mkName dst⟩) false
        (fun th2 => iprop(|={⊤}=> (LLBCFrame ctx.κ ci.γt ci.γf ∗ NaPool ci.γt F ∗
          ⌜th2 = thV⌝ ∗
          (∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))))
        iprop(alloc_info (T := X86_64) idDst .Stack baDst sz0 al0 ∗
          LLBCFrame ctx.κ ci.γt ci.γf ∗ NaPool ci.γt F ∗
          locOwn (GF := GF) ci.γf (.alloc idDst) 0 vi ∗
          locOwn (GF := GF) ci.γf (.alloc id1) 8 v_loc' ∗
          (locOwn (GF := GF) ci.γf (.alloc idDst) 0 vi -∗
            locOwn (GF := GF) ci.γf (.alloc id1) 8 v_loc' -∗
            ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))
        ?_) $$ [Hframe Hpool HoD Ho1 Hc]
      · iintro ⟨#HinfoDst_in, Hf, Hp, HoD', Ho1', Hc'⟩
        ihave HlpV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          (E := ⊤) (F := F) thV f2V dst idDst baDst I.resolvedTy.ty sz0 al0 hcurV $$ []
        · unfold localPlace; isplitr; · ipureintro; exact ⟨hftyV, hgetV⟩
          iexact HinfoDst_in
        unfold LPlaceWP
        ihave Hwplp := HlpV $$ Hf Hp
        iapply (wpi_fupd _).mpr
        iapply wpi_wand $$ Hwplp [HoD' Ho1' Hc']
        iintro %res ⟨%hthV_eq, Hf', Hp', %hpV, %htyV⟩
        rcases res with ⟨⟨pV, tyV⟩, thV1⟩
        dsimp only at hthV_eq hpV htyV
        subst hthV_eq hpV htyV
        imod LLBCFrame.loc_acc ctx.κ ci.γt ci.γf (.alloc idDst) 0 vi $$ HoD' Hf' with ⟨Hcell, Href⟩
        icases locCells_stack_hole_acc ctx.κ ci.γt (baseAddr := baDst) $$ [] [] Hcell with ⟨HownPl, Hcell_back⟩
        · iexact HinfoDst_in
        · iapply HasHolePlace_nil
        irevert HownPl; rw [hiff0.to_eq]; iintro ⟨%mv_v, Hpts_v, Hc_v, Hna_v⟩
        irevert Hpts_v; rw [hr0_eq.1]; iintro Hpts_v
        icases live_place_pts_decode pc.env (stackPlace idDst baDst) (.own 1) mv_v I.resolvedTy.ty $$ Hpts_v with
          ⟨%bs_v, %hdec_v, Hraw_v, #Hvv_v⟩
        imodintro
        iexists mv_v, iprop(val_valid X86_64 pc.env mv_v I.resolvedTy.ty)
        isplitr
        · ipureintro
          refine ⟨I.tyWf.1, borrows_widePtrWf, hstkV, ?_⟩
          iintro #Hv'
          ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost ci.tid
            (Ms := ⊤) pc.env mv_v I.resolvedTy.ty hnsp0 $$ Hv'
          iapply wpi_wand $$ Hdf
          iintro %u _; cases u; iexact Hv'
        isplitl [Hraw_v]
        · unfold live_place_pts
          iexists bs_v; isplitr; · ipureintro; exact hdec_v
          iframe Hraw_v Hvv_v
        isplitr; · iexact Hvv_v
        iintro ⟨Hpts_v', _⟩
        have hownPl_back :
            live_place_pts X86_64 pc.env (stackPlace idDst baDst) (.own 1) mv_v I.resolvedTy.ty ∗
              concretizesApp ctx.κ (TyApp.ofPoly ctx.κ 0) vi mv_v 64 ∗
              (evalTyAppPreds ctx.κ (TyApp.ofPoly ctx.κ 0)).ownNoAddr ci.γt vi ⊢@{IProp GF}
              (evalTyAppPreds ctx.κ (TyApp.ofPoly ctx.κ 0)).ownPlace ci.γt (stackPlace idDst baDst) vi := by
          iintro ⟨Hp, Hcv, Hnav⟩
          rw [hiff0.to_eq]
          iexists mv_v
          rw [← hr0_eq.1]
          iframe Hp Hcv Hnav
        ihave Hcell' := Hcell_back $$ %vi %vi [] [Hpts_v' Hc_v Hna_v]
        · ipureintro; rfl
        · iapply hownPl_back; iframe Hpts_v' Hc_v Hna_v
        imod Href $$ Hcell' with ⟨Hf'', HoD''⟩
        imodintro
        iframe Hf'' Hp'
        isplitr; · ipureintro; rfl
        iintro %st_fin %hsr_fin
        iapply Hc' $$ HoD'' Ho1'
        ipureintro; exact hsr_fin
      · isplitr; · iexact HinfoDst
        iframe Hframe Hpool HoD Ho1 Hc
    · iintro %lid %lty %_ ⟨HoD, Ho1, Hc⟩
      iapply Hc $$ HoD Ho1

private theorem borrows_valueListInst_2 {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {e1 e2 : PolyValueExpr} {ms : List ValueExpr}
    (h : ValueListInst T bundle prog tbl env [e1, e2] ms) :
    ∃ m1 m2, ms = [m1, m2] ∧
      ValueInst T bundle prog tbl env e1 m1 ∧ ValueInst T bundle prog tbl env e2 m2 := by
  cases h with
  | cons _ _ _ _ h1 hrest =>
    cases hrest with
    | cons _ _ _ _ h2 hnil =>
      cases hnil
      exact ⟨_, _, rfl, h1, h2⟩

private def swapPairByValSb : MiniRust.LLBC.StructuredBody :=
  swapPairByValFd.body.get (by decide)

noncomputable def swapPairByValSpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (κ : InstCtx X86_64 GF pc sem) (Guard : LLBCVal → LLBCVal → IProp GF) : LFnSpec GF :=
  { Pre := fun γt args => iprop(∃ (v0 v1 : LLBCVal) (mv : MrValue) (rty8 : ResolvedTy),
      ⌜κ.resolvePoly? 8 false = .ok rty8 ∧
        args = [(mv, rty8.ty)] ∧
        v0 ≠ .bot ∧ v1 ≠ .bot ∧
        v0.hasOuterLoan = false ∧ v1.hasOuterLoan = false ∧
        v0.hasNoBot = true ∧ v1.hasNoBot = true ∧
        v0.hasNoOuterUnsafeCell = true ∧ v1.hasNoOuterUnsafeCell = true⌝ ∗
      concretizesPoly κ 8 (.tuple [v0, v1]) mv ∗
      ownValNoAddr κ γt 8 (.tuple [v0, v1]) ∗
      Guard v0 v1)
    Post := fun γt rv => iprop(∃ (v0 v1 : LLBCVal),
      concretizesPoly κ 8 (.tuple [v1, v0]) rv ∗
      ownValNoAddr κ γt 8 (.tuple [v1, v0]) ∗
      Guard v0 v1) }

private theorem borrows_pair_sized_of_elem_sized {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    {id : PolyTyId} {trIds : List TraitRefId}
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt 1 [0] [] trIds))
    {I : SemTyInterp X86_64 GF pc} (hI0 : κ.tyArgs[0]? = some I)
    {rtyPair : ResolvedTy}
    (hresP : κ.resolvePoly? id false = .ok rtyPair)
    {sz0 : Size} {al0 : Align}
    (hsz0 : I.resolvedTy.pointee.layout = .Sized sz0 al0) :
    ∃ (szP : Size) (alP : Align),
      rtyPair.pointee.layout = .Sized szP alP ∧
      rtyPair.ty.layout? X86_64 = some (.Sized szP alP) ∧
      SpecInt.inBounds szP.bytes .Signed (Target.ptrSize X86_64) = true := by
  have hadt : findAdt? pc.bundle 1 = .ok borrowsPairAdtDecl := by rw [hbundle]; exact borrows_adt1_find o
  have hrP_wf := InstCtx.resolvePoly?_wf κ hresP
  have hpt_wf := hrP_wf.pointee_wf
  have hresP_eq : κ.resolvePoly? id false 64 = .ok rtyPair := hresP
  rcases InstCtx.resolvePoly?_struct_inv κ hgp hadt borrows_adt1_notBox borrows_adt1_fields hresP_eq with
    ⟨rTys, mConsts, rTraits, rFields, sizedFields, head, unsizedField,
      _, hmapF, htup, _, hlay_eq, _, _, huf, _, _, _, _, _, _, _, hcArgs, _,
      rCT, rCTr, htMap, _, hlenCT, htyCT, hptCT, _, _, _, _⟩
  have hlay0_I : I.resolvedTy.ty.layout? X86_64 = some (.Sized sz0 al0) := by
    rw [I.tyWf.layout_eq, hsz0]
  have hun : unsizedField = none := by
    cases h_uf : unsizedField with
    | none => rfl
    | some uf =>
      obtain ⟨hlt, hlen1, _, huf_eq⟩ := huf uf h_uf
      have hadt_bv : adtUsesTypeVarByValue pc.bundle borrowsPairAdtDecl 0 = true := by
        rw [hbundle]; rfl
      simp only [List.zipIdx_cons, Nat.zero_add, List.zipIdx_nil, List.mapM_cons, List.mapM_nil,
        hadt_bv, Bool.not_true, bind, Except.bind, Pure.pure, Except.pure] at htMap
      have hrc_ok : ∃ rc0, rCT = [rc0] ∧
          MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ.monoEnv 0 false 63
            (pc.bundle.hasPointeeOnly && adtUsesTypeVarByValue pc.bundle borrowsPairAdtDecl 0 (includeZeroArray := true)) true = .ok rc0 := by
        cases h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ.monoEnv 0 false 63
            (pc.bundle.hasPointeeOnly && adtUsesTypeVarByValue pc.bundle borrowsPairAdtDecl 0 (includeZeroArray := true)) true with
        | error _ => rw [h0] at htMap; cases htMap
        | ok v => rw [h0] at htMap; cases htMap; exact ⟨v, rfl, rfl⟩
      rcases hrc_ok with ⟨rc0, rfl, hrc0_res⟩
      have hgp0_fresh : getPolyTy? pc.bundle.withFreshClosures 0 = .ok (.TypeVar 0 0) := by
        rw [hbundle]; exact borrows_fresh_getPolyTy0 o
      have hgp0_plain : getPolyTy? pc.bundle 0 = .ok (.TypeVar 0 0) := by
        rw [hbundle]; exact borrows_getPolyTy0 o
      have hrc0_eq : rc0.ty = I.resolvedTy.ty := by
        unfold MiniRust.Poly.resolvePoly? at hrc0_res
        rw [hgp0_plain] at hrc0_res
        dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hrc0_res
        have hmap : κ.monoEnv.tyArgs[0]? = some I.resolvedTy := by dsimp only [InstCtx.monoEnv]; simp [hI0]
        rw [hmap] at hrc0_res; dsimp only at hrc0_res
        cases hpo : I.resolvedTy.isPointeeOnly <;> simp [hpo, throw, throwThe, MonadExceptOf.throw] at hrc0_res
        cases hrc0_res; rfl
      rcases rTys with _ | ⟨rt0, _ | _⟩ <;> try (simp at hlenCT)
      have hrt0_ty : rt0.ty = I.resolvedTy.ty := by
        simp only [List.map_cons, List.cons.injEq] at htyCT; exact htyCT.1.trans hrc0_eq
      simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, Pure.pure, Except.pure] at hmapF
      have hrf_ok : ∃ rf0, rFields = [rf0, rf0] ∧
          MiniRust.Poly.resolvePoly? X86_64 pc.bundle.withFreshClosures
            { tyArgs := [rt0], constArgs := mConsts, traitArgs := rTraits } 0 = .ok rf0 := by
        cases h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle.withFreshClosures
            { tyArgs := [rt0], constArgs := mConsts, traitArgs := rTraits } 0 with
        | error _ => rw [h0] at hmapF; cases hmapF
        | ok v => rw [h0] at hmapF; dsimp only at hmapF; cases hmapF; exact ⟨v, rfl, rfl⟩
      rcases hrf_ok with ⟨rf0, hrF_eq, hrf0_res⟩
      have hrf0_ty : rf0.ty = I.resolvedTy.ty := by
        have hr := resolvePoly?_borrows_var0_fresh_elim hgp0_fresh rfl hrf0_res
        exact hr.1.trans hrt0_ty
      have hlen_rF : rFields.length = 2 := by rw [hrF_eq]; rfl
      have huf_mem : uf ∈ rFields.map (·.ty) := by
        rw [huf_eq]
        exact List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩
      rw [hrF_eq] at huf_mem
      have huf_ty : uf = I.resolvedTy.ty := by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at huf_mem
        rcases huf_mem with rfl | rfl <;> exact hrf0_ty
      rw [htup, h_uf] at hlay_eq
      have hlay_tup : rtyPair.pointee.layout = .Tuple head (.Sized sz0 al0) := by
        change (match uf.layout? X86_64 with | some val => some (.Tuple head val) | none => none) =
          some rtyPair.pointee.layout at hlay_eq
        rw [huf_ty, hlay0_I] at hlay_eq
        exact Option.some.inj hlay_eq.symm
      unfold PointeeInfo.checkWf at hpt_wf
      rw [hlay_tup] at hpt_wf
      simp only [LayoutStrategy.checkWf, bind, Except.bind, LayoutStrategy.isSized, Bool.not_true] at hpt_wf
      cases h1 : head.checkWf X86_64 <;> simp [h1] at hpt_wf
      cases h2 : Target.validSize X86_64 sz0 <;> simp [h2, ensureWfPure] at hpt_wf
  rw [hun] at htup
  have hlay_tup : rtyPair.ty.layout? X86_64 = some (.Sized head.headSizeAndAlign.1 head.headSizeAndAlign.2) := by
    rw [htup]; rfl
  have hpt_sz : rtyPair.pointee.layout = .Sized head.headSizeAndAlign.1 head.headSizeAndAlign.2 := by
    rw [hlay_tup] at hlay_eq; exact Option.some.inj hlay_eq.symm
  have hinb : SpecInt.inBounds head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize X86_64) = true := by
    unfold PointeeInfo.checkWf at hpt_wf
    rw [hpt_sz] at hpt_wf
    simp only [LayoutStrategy.checkWf, ensureWfPure, bind, Except.bind] at hpt_wf
    cases hvs : Target.validSize X86_64 head.headSizeAndAlign.1 <;> simp [hvs] at hpt_wf
    exact hvs
  exact ⟨head.headSizeAndAlign.1, head.headSizeAndAlign.2, hpt_sz, hlay_tup, hinb⟩

/-- Verified polymorphic structured LLBC AST specification for `swap_pair_by_val<T>(p: Pair<T>) -> Pair<T>`
    (`fd 1`), parameterized over an arbitrary `LayoutOracle` `o` and `pc.env.prog` for any sized,
    `Freeze`, `hasNoSafePtrs` semantic type `I`. -/
theorem swapPairByVal_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (hFuel : BundleFuelStable X86_64 pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    (hsem1 : sem.adtEnv 1 = none)
    (κ : InstCtx X86_64 GF pc sem) {I : SemTyInterp X86_64 GF pc}
    (hI0 : κ.tyArgs[0]? = some I)
    (hSized0 : I.resolvedTy.pointee.layout.isSized = true)
    (hfree : I.resolvedTy.pointee.freeze = true)
    (hnsp : I.resolvedTy.ty.hasNoSafePtrs = true)
    {tbl : MonoTables} {mfn : Function}
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl swapPairByValPf κ.monoEnv mfn)
    (TermPost : TerminationInfo → IProp GF)
    (Guard : LLBCVal → LLBCVal → IProp GF) :
    ⊢@{IProp GF} lfn_wp pc TermPost mfn (swapPairByValSpec pc sem κ Guard) := by
  have hlower_pc : AstFunLowered borrowsCrate 8 pc.bundle swapPairByValFd swapPairByValPf := by
    rw [hbundle]; exact swapPairByVal_lowered o
  let ctx : AstFunCtx X86_64 GF pc sem :=
    AstFunCtx.ofStandard κ tbl borrowsCrate 8 swapPairByValFd swapPairByValSb swapPairByValPf mfn
      borrows_widePtrWf rfl hlower_pc hstd swapPairByVal_noDrop
  have hloc0_ok := hstd.locals_ok 0 8 (by decide)
  rcases hloc0_ok with ⟨rty8, hres8, hmfn_l0⟩
  have hloc1_ok := hstd.locals_ok 1 8 (by decide)
  rcases hloc1_ok with ⟨rty8', hres8', hmfn_l1⟩
  have hrty8_eq : rty8' = rty8 := by rw [hres8] at hres8'; cases hres8'; rfl
  rw [hrty8_eq] at hmfn_l1
  have hloc2_ok := hstd.locals_ok 2 0 (by decide)
  rcases hloc2_ok with ⟨rty0, hres0, hmfn_l2⟩
  have hloc3_ok := hstd.locals_ok 3 0 (by decide)
  rcases hloc3_ok with ⟨rty0', hres0', hmfn_l3⟩
  have hrty0_eq : rty0' = rty0 := by rw [hres0] at hres0'; cases hres0'; rfl
  rw [hrty0_eq] at hmfn_l3
  have hres0_inst : ctx.κ.resolvePoly? 0 false = .ok rty0 := hres0
  have hres8_inst : ctx.κ.resolvePoly? 8 false = .ok rty8 := hres8
  have hgp8 : getPolyTy? pc.bundle 8 = .ok (.Adt 1 [0] [] [5, 6]) := by
    rw [hbundle]; rfl
  obtain ⟨sz0, al0, hsz0_pt⟩ : ∃ sz0 al0, I.resolvedTy.pointee.layout = .Sized sz0 al0 := by
    cases h : I.resolvedTy.pointee.layout with
    | Sized sz al => exact ⟨sz, al, rfl⟩
    | _ => simp [h, LayoutStrategy.isSized] at hSized0
  have hlay0 : I.resolvedTy.ty.layout? X86_64 = some (.Sized sz0 al0) := by
    rw [I.tyWf.layout_eq, hsz0_pt]
  have hr0_eq := borrows_resolve_var0 ctx.κ hbundle hI0 hres0_inst
  have hlay0' : rty0.ty.layout? X86_64 = some (.Sized sz0 al0) := by rw [hr0_eq.1]; exact hlay0
  have hwf0 : rty0.ty.Wf X86_64 pc.env.prog := by rw [hr0_eq.1]; exact I.tyWf.1
  have hpts_sz0 : I.resolvedTy.pointee.layout = .Sized sz0 al0 := hsz0_pt
  obtain ⟨sz8, al8, hsz8_pt, hlay8_sz, hsz8_inb⟩ :=
    borrows_pair_sized_of_elem_sized ctx.κ hbundle hgp8 hI0 hres8_inst hsz0_pt
  have hpt8_sz : rty8.pointee.layout.isSized = true := by rw [hsz8_pt]; rfl
  obtain ⟨off0, off1, head, rTraits', htup, hwf8, hlay8, hfr8_imp, hnsp8_imp, hct8, hal_pair⟩ :=
    borrows_pair_struct_info ctx.κ hbundle hgp8 hI0 hres0_inst hres8_inst hpts_sz0 hsz8_pt
  have hfr8 : rty8.pointee.freeze = true := hfr8_imp hfree
  have hnsp8 : rty8.ty.hasNoSafePtrs = true := hnsp8_imp hnsp
  have ⟨hoff0_le, hoff1_le⟩ : off0 ≤ sz8 ∧ off1 ≤ sz8 := by
    obtain ⟨hf_wf, _⟩ := Ty.wf_tuple_none X86_64 pc.env.prog [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head (htup ▸ hwf8)
    have hhead_al : head.headSizeAndAlign = (sz8, al8) := by rw [htup] at hlay8_sz; cases hlay8_sz; rfl
    have hle_end : head.«end».raw ≤ sz8.raw := by
      have h := Size.le_alignTo head.«end» head.align
      change head.«end».raw ≤ head.headSizeAndAlign.1.raw at h
      rw [hhead_al] at h; exact h
    obtain ⟨_, fsz0, fal0, hfl0, hfb0⟩ := hf_wf (off0, I.resolvedTy.ty) (by simp)
    obtain ⟨_, fsz1, fal1, hfl1, hfb1⟩ := hf_wf (off1, I.resolvedTy.ty) (by simp)
    rw [hlay0] at hfl0 hfl1; cases hfl0; cases hfl1
    dsimp only at hfb0 hfb1
    exact ⟨by change off0.raw ≤ sz8.raw; omega, by change off1.raw ≤ sz8.raw; omega⟩
  have hargs_noSafe : ∀ loc aty, loc ∈ ctx.mfn.args → ctx.mfn.locals.get loc = some aty →
      aty.Wf X86_64 pc.env.prog ∧ aty.hasNoSafePtrs = true := by
    intro loc aty hmem hget
    have hargs_eq : ctx.mfn.args = [⟨mkName 1⟩] := hstd.args_eq
    rw [hargs_eq, List.mem_singleton] at hmem
    subst hmem
    change mfn.locals.get ⟨mkName 1⟩ = some aty at hget
    rw [hmfn_l1] at hget; cases hget
    exact ⟨hwf8, hnsp8⟩
  change ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn (swapPairByValSpec pc sem κ Guard)
  iapply (lfn_wp_of_AstFun_entryReg_noSafePtrs_ctx ctx TermPost (swapPairByValSpec pc sem κ Guard) iprop(emp) hargs_noSafe)
  · intro γt args
    iintro Hpre
    iunfold swapPairByValSpec at Hpre
    icases Hpre with ⟨%v0, %v1, %mv, %rty8', %⟨hres8'', hargs_eq, hv0_ne, hv1_ne, hv0_no, hv1_no, hv0_bot, hv1_bot, hv0_uc, hv1_uc⟩, Hc, Hna, Hg⟩
    have hr8_eq : rty8' = rty8 := by
      change resolvePoly? X86_64 pc.bundle κ.monoEnv 8 false = .ok rty8' at hres8''
      rw [hres8] at hres8''; cases hres8''; rfl
    rw [hr8_eq] at hargs_eq
    isplitl [Hc Hna Hg]
    · iunfold swapPairByValSpec
      iexists v0, v1, mv, rty8
      isplitr; · ipureintro; exact ⟨hres8, hargs_eq, hv0_ne, hv1_ne, hv0_no, hv1_no, hv0_bot, hv1_bot, hv0_uc, hv1_uc⟩
      iframe Hc Hna Hg
    · ipureintro
      intro loc cval cty hmem
      have hargs_mfn : ctx.mfn.args = [⟨mkName 1⟩] := hstd.args_eq
      rw [hargs_mfn, hargs_eq] at hmem
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _, rfl⟩
      exact hmfn_l1
  · intro ci ret_ptr arg_ptrs args fr0 st0
    iintro %hp _ Hpre Hef0 Hret Hargs HtokRet
    iunfold swapPairByValSpec at Hpre
    icases Hpre with ⟨%v0, %v1, %mv, %rty8', %⟨hres8'', hargs_eq, hv0_ne, hv1_ne, hv0_no, hv1_no, hv0_bot, hv1_bot, hv0_uc, hv1_uc⟩, Hconc_in, Hna_in, Hguard⟩
    have hr8_eq : rty8' = rty8 := by
      change resolvePoly? X86_64 pc.bundle κ.monoEnv 8 false = .ok rty8' at hres8''
      rw [hres8] at hres8''; cases hres8''; rfl
    rw [hr8_eq] at hargs_eq
    subst hargs_eq
    have hap1 : arg_ptrs.length = 1 := hp.2.2.2.2.1
    rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hap1
    have hmfn_args : ctx.mfn.args = [⟨mkName 1⟩] := hstd.args_eq
    irevert Hargs; rw [hmfn_args]; iintro Hargs
    iunfold live_frame_args_pts at Hargs
    irevert Hargs; dsimp only [listSep, List.zip_cons_cons, List.zip_nil_right]; iintro Hargs
    icases Hargs with ⟨Ha1, _⟩
    iunfold live_frame_arg_pts at Ha1
    icases Ha1 with ⟨%id1, %sz1', %al1', %ty1', %⟨hget1, hfty1, _, hprov1, hba1_pos, hal1, hlay1, hba1_inb⟩, Htok1, Hp1⟩
    have hfty1' : ty1' = rty8.ty := by
      have h1 : fr0.func.locals.get ⟨mkName 1⟩ = some rty8.ty := by rw [hp.2.1]; exact hmfn_l1
      rw [h1] at hfty1; cases hfty1; rfl
    subst hfty1'
    rw [hlay8_sz] at hlay1; cases hlay1
    have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
      cases p1; exact congrArg (ThinPointer.mk _) hprov1
    have hmfn_ret : ctx.mfn.ret = ⟨mkName 0⟩ := hstd.ret_eq
    have hret_ty_eq : ci.callee_ret_ty = rty8.ty :=
      Option.some.inj (Eq.symm ((show ctx.mfn.locals.get ctx.mfn.ret = some rty8.ty by
        rw [hmfn_ret]; exact hmfn_l0).symm.trans ci.hret_ty))
    iunfold live_frame_ret_pts at Hret
    icases Hret with ⟨%id0, %sz0', %al0', %⟨hget0, hprov0, _, _, hlay0_ret, _⟩, Htok0, Hp0⟩
    rw [hret_ty_eq] at hlay0_ret
    rw [hlay8_sz] at hlay0_ret; cases hlay0_ret
    have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
    irevert Hp0; rw [hret_ty_eq, hret_eq, borrows_stackPlace_widen_eq]; iintro Hun0
    irevert Hp1; dsimp only; rw [hp1_eq, borrows_stackPlace_widen_eq]; iintro Hp1
    icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr sz8 al8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
    icases stackSlotTok_extract_info id1 .Stack p1.addr sz8 al8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
    have hloc0_get : fr0.locals.get ⟨mkName 0⟩ = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [← hret_eq, ← hmfn_ret, ← hp.2.1]; exact hget0
    have hloc1_get : fr0.locals.get ⟨mkName 1⟩ = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [← hp1_eq]; exact hget1
    have hperm0 : fr0.locals.entries.Perm [(⟨mkName 0⟩, ret_ptr), (⟨mkName 1⟩, p1)] := by
      have hp_perm := hp.2.2.2.2.2.2.1
      rw [hmfn_ret, hmfn_args] at hp_perm
      exact hp_perm
    have hget2_none : fr0.locals.get ⟨mkName 2⟩ = none :=
      localName_specMap_get_none_of_perm hperm0 (fun p hpm => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hpm
        rcases hpm with h | h <;> rw [h] <;> dsimp only <;> decide)
    have hget3_none0 : fr0.locals.get ⟨mkName 3⟩ = none :=
      localName_specMap_get_none_of_perm hperm0 (fun p hpm => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hpm
        rcases hpm with h | h <;> rw [h] <;> dsimp only <;> decide)
    have hnone1 : Iris.Std.get? (∅ : RtLocMap GhostSlotVal) (RtLoc.alloc id1) = none := rfl
    have hownPl1 : live_place_pts X86_64 pc.env (stackPlace id1 p1.addr) (.own 1) mv rty8.ty ∗
        concretizesPoly κ 8 (.tuple [v0, v1]) mv ∗
        ownValNoAddr κ ci.γt 8 (.tuple [v0, v1]) ⊢@{IProp GF}
        ownValPlace κ ci.γt (stackPlace id1 p1.addr) 8 (.tuple [v0, v1]) := by
      have hres8_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ 8) false 64 = .ok rty8 :=
        (TyApp.resolve?_ofPoly pc κ 8 false 64).trans hres8
      have hno12 : (LLBCVal.tuple [v0, v1]).hasOuterLoan = false := by
        simp [LLBCVal.hasOuterLoan, hv0_no, hv1_no]
      have hbot12 : (LLBCVal.tuple [v0, v1]).hasNoBot = true := by
        simp [LLBCVal.hasNoBot, hv0_bot, hv1_bot]
      have huc12 : (LLBCVal.tuple [v0, v1]).hasNoOuterUnsafeCell = true := by
        simp [LLBCVal.hasNoOuterUnsafeCell, hv0_uc, hv1_uc]
      have hadt12 : rty8.pointee.freeze = true ∨ (LLBCVal.tuple [v0, v1]).hasNoOuterAdt = true := Or.inl hfr8
      have hiff8 := evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ
        (TyApp.traitRefsWf_ofPoly κ 8) (tyAppNoCycleStubs_ofPoly κ 8)
        hres8_app hpt8_sz ci.γt (stackPlace id1 p1.addr) (.tuple [v0, v1]) hno12 hbot12 huc12 hadt12
      iintro ⟨Hp, Hc, Hna⟩
      unfold ownValPlace
      rw [hiff8.to_eq]
      iexists mv
      unfold concretizesPoly ownValNoAddr at *
      iframe Hp Hc Hna
    imod (astEntry_insert_stack_slot ctx ci ∅ hnone1 hres8_inst hlay8_sz (v := .tuple [v0, v1])) $$
        Hef0 Htok1 [Hp1 Hconc_in Hna_in] with ⟨Hef1, Hown1⟩
    · dsimp only [ctx, AstFunCtx.ofStandard]
      iapply hownPl1; iframe Hp1 Hconc_in Hna_in
    imodintro
    iexists _
    isplitl [Hef1]; · iexact Hef1
    have hal_tup1 : tupleFieldsAligned X86_64 (stackPlace id1 p1.addr) [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] = true :=
      (hal_pair (stackPlace id1 p1.addr) rfl hal1).1
    have hctx_argc : ctx.sb.argCount = 1 := rfl
    have hctx_locs : ctx.pf.locals = [(0, 8), (1, 8), (2, 0), (3, 0)] := rfl
    ast_unfold_body
    -- 1. StorageLive 0 (skip)
    iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) (by rw [hctx_argc]; decide))
    iintro %st1 %hst1
    have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
      rw [hst1]; exact hp.1
    -- 2. StorageLive 2 (fresh)
    iapply (last_storageLive_fresh' (by rw [hctx_argc]; decide) (by rw [hctx_locs]; decide) hres0_inst hlay0' hwf0)
    iintro %fr_sl2 %⟨hst_sl2, hfn_sl2, hsort_sl2⟩
    have hfr_sl2_eq : fr_sl2 = fr0 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl2.symm.trans hst1_th)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    isplitr; · ipureintro; rw [hfr_sl2_eq]; exact hget2_none
    iintro %id2 %ba2 %fr2 %st2 %⟨hba2_pos, hal2, hba2_inb, hsort2, hfn2, hloc2_ins, hother2, hst2_th⟩ #Hlp2 Hown2
    irevert Hlp2; rw [hr0_eq.1]; iintro #Hlp2
    have hloc1_2 : fr2.locals.get ⟨mkName 1⟩ = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hother2 ⟨mkName 1⟩ (by decide), hfr_sl2_eq]; exact hloc1_get
    have hloc0_2 : fr2.locals.get ⟨mkName 0⟩ = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [hother2 ⟨mkName 0⟩ (by decide), hfr_sl2_eq]; exact hloc0_get
    have hlp1_2_ent : alloc_info (T := X86_64) id1 .Stack p1.addr sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr2 1 id1 p1.addr rty8.ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn2]; exact hmfn_l1, hloc1_2⟩
      · iexact H
    ihave #Hlp1_2 := hlp1_2_ent $$ Hinfo1
    -- 3. _2 := Move(_1.f1)
    have hset1 : setHole (LLBCVal.tuple [v0, v1]) [.field 1] .bot = some (.tuple [v0, .bot]) := rfl
    iapply (borrows_step_move_pairField_to_local (ctx := ctx) (ci := ci) hFuel hSemWf hbundle rfl rfl hsem1 hI0 hres0_inst hres8_inst
      htup hwf8 hlay0 hlay8_sz hsz8_inb hfr8 hct8 hfree hnsp 2 1 (.inr rfl) (by rfl) hoff1_le fr2
      (by rw [hst2_th, Thread.curFrame_append_singleton]) id2 ba2 id1 p1.addr hba1_inb hba1_pos hal_tup1
      (v0 := v0) (v1 := v1) (vi := v1) (v_loc' := .tuple [v0, .bot]) rfl hset1
      ⟨hv0_ne, hv0_no, hv0_bot, hv0_uc, Or.inl hfree⟩
      (.inl ⟨hv1_ne, hv1_no, hv1_bot, hv1_uc, Or.inl hfree⟩)
      ⟨hv1_ne, hv1_no, hv1_bot, hv1_uc, Or.inl hfree⟩ hpts_sz0) $$ Hlp2 Hlp1_2 Hown2 Hown1
    iintro Hown2 Hown1 %st3 %hst3
    rcases borrows_sameRuntime_frame hst3 hst2_th with ⟨fr3_in, hst3_th, hfn3_in, hloc3_in⟩
    have hget3_none : fr3_in.locals.get ⟨mkName 3⟩ = none := by
      rw [hloc3_in, hother2 ⟨mkName 3⟩ (by decide), hfr_sl2_eq]; exact hget3_none0
    -- 4. StorageLive 3 (fresh)
    iapply (last_storageLive_fresh' (by rw [hctx_argc]; decide) (by rw [hctx_locs]; decide) hres0_inst hlay0' hwf0)
    iintro %fr_sl3 %⟨hst_sl3, hfn_sl3, _⟩
    have hfr_sl3_eq : fr_sl3 = fr3_in := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl3.symm.trans hst3_th)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    isplitr; · ipureintro; rw [hfr_sl3_eq]; exact hget3_none
    iintro %id3 %ba3 %fr3 %st4 %⟨hba3_pos, hal3, hba3_inb, hsort3, hfn3, hloc3_ins, hother3, hst4_th⟩ #Hlp3 Hown3
    irevert Hlp3; rw [hr0_eq.1]; iintro #Hlp3
    have hloc1_3 : fr3.locals.get ⟨mkName 1⟩ = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hother3 ⟨mkName 1⟩ (by decide), hfr_sl3_eq, hloc3_in]; exact hloc1_2
    have hloc0_3 : fr3.locals.get ⟨mkName 0⟩ = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [hother3 ⟨mkName 0⟩ (by decide), hfr_sl3_eq, hloc3_in]; exact hloc0_2
    have hlp1_3_ent : alloc_info (T := X86_64) id1 .Stack p1.addr sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr3 1 id1 p1.addr rty8.ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn3]; exact hmfn_l1, hloc1_3⟩
      · iexact H
    ihave #Hlp1_3 := hlp1_3_ent $$ Hinfo1
    -- 5. _3 := Move(_1.f0)
    have hset0 : setHole (LLBCVal.tuple [v0, .bot]) [.field 0] .bot = some (.tuple [.bot, .bot]) := rfl
    iapply (borrows_step_move_pairField_to_local (ctx := ctx) (ci := ci) hFuel hSemWf hbundle rfl rfl hsem1 hI0 hres0_inst hres8_inst
      htup hwf8 hlay0 hlay8_sz hsz8_inb hfr8 hct8 hfree hnsp 3 0 (.inl rfl) (by rfl) hoff0_le fr3
      (by rw [hst4_th, Thread.curFrame_append_singleton]) id3 ba3 id1 p1.addr hba1_inb hba1_pos hal_tup1
      (v0 := v0) (v1 := .bot) (vi := v0) (v_loc' := .tuple [.bot, .bot]) rfl hset0
      ⟨hv0_ne, hv0_no, hv0_bot, hv0_uc, Or.inl hfree⟩
      (.inr ⟨rfl, rfl⟩)
      ⟨hv0_ne, hv0_no, hv0_bot, hv0_uc, Or.inl hfree⟩ hpts_sz0) $$ Hlp3 Hlp1_3 Hown3 Hown1
    iintro Hown3 Hown1 %st5 %hst5
    rcases borrows_sameRuntime_frame hst5 hst4_th with ⟨fr5, hst5_th, hfn5, hloc5⟩
    have hloc0_5 : fr5.locals.get ⟨mkName 0⟩ = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [hloc5]; exact hloc0_3
    have hloc1_5 : fr5.locals.get ⟨mkName 1⟩ = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hloc5]; exact hloc1_3
    have hlp2_eq : localPlace (GF := GF) X86_64 fr2 2 id2 ba2 I.resolvedTy.ty sz0 al0 =
        iprop(⌜fr2.func.locals.get ⟨mkName 2⟩ = some I.resolvedTy.ty ∧
            fr2.locals.get ⟨mkName 2⟩ = some { addr := ba2, provenance := some (id2, ()) }⌝ ∗
          alloc_info (T := X86_64) id2 .Stack ba2 sz0 al0) := by
      unfold localPlace; rfl
    have hlp3_eq : localPlace (GF := GF) X86_64 fr3 3 id3 ba3 I.resolvedTy.ty sz0 al0 =
        iprop(⌜fr3.func.locals.get ⟨mkName 3⟩ = some I.resolvedTy.ty ∧
            fr3.locals.get ⟨mkName 3⟩ = some { addr := ba3, provenance := some (id3, ()) }⌝ ∗
          alloc_info (T := X86_64) id3 .Stack ba3 sz0 al0) := by
      unfold localPlace; rfl
    ihave #Hlp2_cp := Hlp2
    irevert Hlp2_cp; rw [hlp2_eq]; iintro ⟨⟨_, %hloc2_2⟩, #Hinfo2⟩
    ihave #Hlp3_cp := Hlp3
    irevert Hlp3_cp; rw [hlp3_eq]; iintro ⟨⟨_, %hloc3_3⟩, #Hinfo3⟩
    have hloc2_5 : fr5.locals.get ⟨mkName 2⟩ = some { addr := ba2, provenance := some (id2, ()) } := by
      rw [hloc5, hother3 ⟨mkName 2⟩ (by decide), hfr_sl3_eq, hloc3_in]; exact hloc2_2
    have hloc3_5 : fr5.locals.get ⟨mkName 3⟩ = some { addr := ba3, provenance := some (id3, ()) } := by
      rw [hloc5]; exact hloc3_3
    have hlp0_5_ent : alloc_info (T := X86_64) id0 .Stack ret_ptr.addr sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr5 0 id0 ret_ptr.addr rty8.ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn5, hfn3]; exact hmfn_l0, hloc0_5⟩
      · iexact H
    have hlp2_5_ent : alloc_info (T := X86_64) id2 .Stack ba2 sz0 al0 ⊢@{IProp GF}
        localPlace X86_64 fr5 2 id2 ba2 rty0.ty sz0 al0 := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn5, hfn3]; exact hmfn_l2, hloc2_5⟩
      · iexact H
    have hlp3_5_ent : alloc_info (T := X86_64) id3 .Stack ba3 sz0 al0 ⊢@{IProp GF}
        localPlace X86_64 fr5 3 id3 ba3 rty0.ty sz0 al0 := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn5, hfn3]; exact hmfn_l3, hloc3_5⟩
      · iexact H
    ihave #Hlp0_5 := hlp0_5_ent $$ Hinfo0
    ihave #Hlp2_5 := hlp2_5_ent $$ Hinfo2
    ihave #Hlp3_5 := hlp3_5_ent $$ Hinfo3
    -- 6. _0 := Aggregate(Pair, [Move(_2), Move(_3)])
    have hnot_box6 : (∀ op, MiniRust.LLBC.Rvalue.Aggregate (.Adt llbcPairByValRef none none)
          [.Move { kind := .Local 2, ty := .TypeVar { depth := 0, id := 0 } },
           .Move { kind := .Local 3, ty := .TypeVar { depth := 0, id := 0 } }] ≠
          .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
        (isLoweredBoxTy ctx.krate (.Adt llbcPairByValRef) = false ∨
          ∀ ref ptrOp extraOps, MiniRust.LLBC.Rvalue.Aggregate (.Adt llbcPairByValRef none none)
            [.Move { kind := .Local 2, ty := .TypeVar { depth := 0, id := 0 } },
             .Move { kind := .Local 3, ty := .TypeVar { depth := 0, id := 0 } }] ≠
            .Aggregate (.Adt ref none none) (ptrOp :: extraOps)) :=
      ⟨(fun _ h => by cases h), Or.inl rfl⟩
    iapply (last_assign_noSafePtrs_uninit' hnot_box6)
    iintro %mD6 %mR6 %mmD6 %mmR6 %⟨hplD6, hrlR6, hpiD6, hviR6⟩
    rw [show ctx.krate = borrowsCrate from rfl, show ctx.ptrSize = 8 from rfl, hbundle] at hplD6 hrlR6
    have hmD6_eq : mD6 = .Local 0 := borrows_placeLowers_local hplD6
    subst hmD6_eq
    have hmmD6_eq : mmD6 = .Local ⟨mkName 0⟩ := by cases hpiD6; rfl
    subst hmmD6_eq
    have hnn_ref : isNonNullRef borrowsCrate llbcPairByValRef = false := rfl
    have hnb_pair : isLoweredBoxTy borrowsCrate (.Adt llbcPairByValRef) = false := rfl
    have hnd_pair : isDynMetadataTy borrowsCrate (.Adt llbcPairByValRef) = false := rfl
    obtain ⟨mOp2, mOp3, pt6, hmR6_eq, htyl6, hop2, hop3⟩ :=
      borrows_rvalueLowers_adt2 hnn_ref hnb_pair hnd_pair hrlR6
    have hpt6_eq : pt6 = 8 := borrows_tyLowers_pairByVal htyl6
    subst hpt6_eq
    have hmOp2_eq : mOp2 = .Load (.Local 2) := borrows_opLowers_moveLocal hop2
    have hmOp3_eq : mOp3 = .Load (.Local 3) := borrows_opLowers_moveLocal hop3
    subst hmOp2_eq hmOp3_eq hmR6_eq
    have hfr5_cur : st5.th.curFrame = .ret fr5 := by rw [hst5_th, Thread.curFrame_append_singleton]
    ihave Hlp0_wp := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      (E := ⊤) (F := ci.entryMask) st5.th fr5 0 id0 ret_ptr.addr rty8.ty sz8 al8 hfr5_cur $$ Hlp0_5
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hun0 Hown2 Hown3 Hown1 Htok0 HtokRet Hguard] Hlp0_wp
    iintro %p0' %ty0' ⟨%hp0', %hty0'⟩
    subst hp0' hty0'
    let Φ_tup : MrValue → _root_.MiniRust.Ty → IProp GF := fun mv_out ty_out =>
      iprop(∃ mv2 mv3, ⌜mv_out = .Tuple [mv2, mv3] ∧ ty_out = rty8.ty⌝ ∗
        locOwn (GF := GF) ci.γf (.alloc id2) 0 .bot ∗
        locOwn (GF := GF) ci.γf (.alloc id3) 0 .bot ∗
        I.concretizes v1 mv2 ∗ I.concretizes v0 mv3 ∗
        I.ownNoAddr ci.γt v1 ∗ I.ownNoAddr ci.γt v0)
    let P_tup : IProp GF := iprop(localPlace (GF := GF) X86_64 fr5 2 id2 ba2 rty0.ty sz0 al0 ∗
      localPlace (GF := GF) X86_64 fr5 3 id3 ba3 rty0.ty sz0 al0 ∗
      locOwn (GF := GF) ci.γf (.alloc id2) 0 v1 ∗
      locOwn (GF := GF) ci.γf (.alloc id3) 0 v0)
    have hval_tup_ent : P_tup ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤
          ci.entryMask ci.entryMask st5.th mmR6 Φ_tup :=
      lval_valueInst_tuple ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        st5.th hviR6 Φ_tup P_tup (fun mElems mTy hres_pair hvs => by
    obtain ⟨mm2, mm3, rfl, hv2, hv3⟩ := borrows_valueListInst_2 hvs
    have hm2_eq : mm2 = ValueExpr.Load (.Local ⟨mkName 2⟩) := by
      cases hv2 with
      | load _ _ hpi => cases hpi; rfl
    have hm3_eq : mm3 = ValueExpr.Load (.Local ⟨mkName 3⟩) := by
      cases hv3 with
      | load _ _ hpi => cases hpi; rfl
    rw [hm2_eq, hm3_eq]
    have hmty_eq : mTy = rty8.ty := by
      unfold resolvePolyTy? at hres_pair
      rw [show ctx.κ.monoEnv = κ.monoEnv from rfl, hres8] at hres_pair; cases hres_pair; rfl
    subst hmty_eq
    have hlp2_eq_fr5 : localPlace (GF := GF) X86_64 fr5 2 id2 ba2 rty0.ty sz0 al0 =
        iprop(⌜fr5.func.locals.get ⟨mkName 2⟩ = some rty0.ty ∧
            fr5.locals.get ⟨mkName 2⟩ = some { addr := ba2, provenance := some (id2, ()) }⌝ ∗
          alloc_info (T := X86_64) id2 .Stack ba2 sz0 al0) := by
      unfold localPlace; rfl
    have hlp3_eq_fr5 : localPlace (GF := GF) X86_64 fr5 3 id3 ba3 rty0.ty sz0 al0 =
        iprop(⌜fr5.func.locals.get ⟨mkName 3⟩ = some rty0.ty ∧
            fr5.locals.get ⟨mkName 3⟩ = some { addr := ba3, provenance := some (id3, ()) }⌝ ∗
          alloc_info (T := X86_64) id3 .Stack ba3 sz0 al0) := by
      unfold localPlace; rfl
    have hmove2 : localPlace (GF := GF) X86_64 fr5 2 id2 ba2 rty0.ty sz0 al0 ∗
        locOwn (GF := GF) ci.γf (.alloc id2) 0 v1 ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤
          ci.entryMask ci.entryMask st5.th (.Load (.Local ⟨mkName 2⟩))
          (fun mv2 ty2 => iprop(⌜ty2 = I.resolvedTy.ty⌝ ∗
            locOwn (GF := GF) ci.γf (.alloc id2) 0 .bot ∗
            I.concretizes v1 mv2 ∗ I.ownNoAddr ci.γt v1)) := by
      refine lval_move_noSafePtrs_root hFuel hSemWf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost
        ci.tid st5.th (.Local ⟨mkName 2⟩) _ _ ?_
      iintro ⟨#Hlp2', Hown2'⟩
      ihave Hlp2_wp := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        (E := ⊤) (F := ci.entryMask) st5.th fr5 2 id2 ba2 rty0.ty sz0 al0 hfr5_cur $$ Hlp2'
      ihave #Hlp2_cp' := Hlp2'
      irevert Hlp2_cp'; rw [hlp2_eq_fr5]; iintro ⟨_, #Hinfo2'⟩
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hown2'] Hlp2_wp
      iintro %p2' %ty2' ⟨%hp2', %hty2'⟩
      subst hp2' hty2'
      iexists id2, 0, v1, ba2, sz0, al0, rty0
      have hpt0_sz : rty0.pointee.layout.isSized = true := by rw [hr0_eq.2, hpts_sz0]; rfl
      have hpt0_fr : rty0.pointee.freeze = true ∨ v1.hasNoOuterAdt = true := Or.inl (by rw [hr0_eq.2]; exact hfree)
      isplitr
      · ipureintro; exact ⟨rfl, rfl, hres0_inst, hwf0, by rw [hr0_eq.1]; exact hnsp,
          hv1_no, hv1_bot, hv1_uc, hpt0_sz, hpt0_fr⟩
      isplitr; · iexact Hinfo2'
      isplitl [Hown2']; · iexact Hown2'
      iintro %mv2 Hown2_bot Hc2 Hna2
      irevert Hna2; dsimp only [ownValNoAddr]
      rw [borrows_var0_evalOwnNoAddr ctx.κ hbundle hI0 hres0_inst ci.γt hv1_ne hv1_no]
      iintro Hna2
      rw [hr0_eq.1, borrows_var0_concretizes ctx.κ hbundle hI0 hres0_inst v1 mv2]
      isplitr; · ipureintro; rfl
      iframe Hown2_bot Hc2 Hna2
    have hmove3 : localPlace (GF := GF) X86_64 fr5 3 id3 ba3 rty0.ty sz0 al0 ∗
        locOwn (GF := GF) ci.γf (.alloc id3) 0 v0 ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤
          ci.entryMask ci.entryMask st5.th (.Load (.Local ⟨mkName 3⟩))
          (fun mv3 ty3 => iprop(⌜ty3 = I.resolvedTy.ty⌝ ∗
            locOwn (GF := GF) ci.γf (.alloc id3) 0 .bot ∗
            I.concretizes v0 mv3 ∗ I.ownNoAddr ci.γt v0)) := by
      refine lval_move_noSafePtrs_root hFuel hSemWf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost
        ci.tid st5.th (.Local ⟨mkName 3⟩) _ _ ?_
      iintro ⟨#Hlp3', Hown3'⟩
      ihave Hlp3_wp := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        (E := ⊤) (F := ci.entryMask) st5.th fr5 3 id3 ba3 rty0.ty sz0 al0 hfr5_cur $$ Hlp3'
      ihave #Hlp3_cp' := Hlp3'
      irevert Hlp3_cp'; rw [hlp3_eq_fr5]; iintro ⟨_, #Hinfo3'⟩
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hown3'] Hlp3_wp
      iintro %p3' %ty3' ⟨%hp3', %hty3'⟩
      subst hp3' hty3'
      iexists id3, 0, v0, ba3, sz0, al0, rty0
      have hpt0_sz : rty0.pointee.layout.isSized = true := by rw [hr0_eq.2, hpts_sz0]; rfl
      have hpt0_fr : rty0.pointee.freeze = true ∨ v0.hasNoOuterAdt = true := Or.inl (by rw [hr0_eq.2]; exact hfree)
      isplitr
      · ipureintro; exact ⟨rfl, rfl, hres0_inst, hwf0, by rw [hr0_eq.1]; exact hnsp,
          hv0_no, hv0_bot, hv0_uc, hpt0_sz, hpt0_fr⟩
      isplitr; · iexact Hinfo3'
      isplitl [Hown3']; · iexact Hown3'
      iintro %mv3 Hown3_bot Hc3 Hna3
      irevert Hna3; dsimp only [ownValNoAddr]
      rw [borrows_var0_evalOwnNoAddr ctx.κ hbundle hI0 hres0_inst ci.γt hv0_ne hv0_no]
      iintro Hna3
      rw [hr0_eq.1, borrows_var0_concretizes ctx.κ hbundle hI0 hres0_inst v0 mv3]
      isplitr; · ipureintro; rfl
      iframe Hown3_bot Hc3 Hna3
    have hlist_wp :
        localPlace (GF := GF) X86_64 fr5 2 id2 ba2 rty0.ty sz0 al0 ∗
          localPlace (GF := GF) X86_64 fr5 3 id3 ba3 rty0.ty sz0 al0 ∗
          locOwn (GF := GF) ci.γf (.alloc id2) 0 v1 ∗
          locOwn (GF := GF) ci.γf (.alloc id3) 0 v0 ⊢@{IProp GF}
        LValListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤
          ci.entryMask ci.entryMask st5.th
          [.Load (.Local ⟨mkName 2⟩), .Load (.Local ⟨mkName 3⟩)]
          (fun vals => Φ_tup (.Tuple vals) rty8.ty) := by
      iintro ⟨#Hp2, #Hp3, Ho2, Ho3⟩
      iapply (LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        (F₂ := ci.entryMask) st5.th (.Load (.Local ⟨mkName 2⟩)) [.Load (.Local ⟨mkName 3⟩)] _ P_tup)
      · iintro ⟨#Hp2_i, #Hp3_i, Ho2', Ho3'⟩
        ihave H2 := hmove2 $$ [Ho2']
        · isplitr; · iexact Hp2_i
          iexact Ho2'
        iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Ho3'] H2
        iintro %mv2 %ty2 ⟨_, Ho2_bot, Hc2, Hna2⟩
        let P_mid : IProp GF := iprop(localPlace (GF := GF) X86_64 fr5 3 id3 ba3 rty0.ty sz0 al0 ∗
          locOwn (GF := GF) ci.γf (.alloc id2) 0 .bot ∗
          locOwn (GF := GF) ci.γf (.alloc id3) 0 v0 ∗
          I.concretizes v1 mv2 ∗ I.ownNoAddr ci.γt v1)
        iapply (LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          (F₂ := ci.entryMask) st5.th (.Load (.Local ⟨mkName 3⟩)) [] _ P_mid)
        · iintro ⟨#Hp3_m, Ho2_bot', Ho3'', Hc2', Hna2'⟩
          ihave H3 := hmove3 $$ [Ho3'']
          · isplitr; · iexact Hp3_m
            iexact Ho3''
          iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
            [Ho2_bot' Hc2' Hna2'] H3
          iintro %mv3 %ty3 ⟨_, Ho3_bot, Hc3, Hna3⟩
          ihave Hnil := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost
            ci.tid (E := ⊤) (F := ci.entryMask) st5.th $$ []
          · itrivial
          iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
            [Ho2_bot' Ho3_bot Hc2' Hc3 Hna2' Hna3] Hnil
          iintro %mvs %hmvs
          subst hmvs
          dsimp only [Φ_tup]
          iexists mv2, mv3
          isplitr; · ipureintro; exact ⟨rfl, rfl⟩
          iframe Ho2_bot' Ho3_bot Hc2' Hc3 Hna2' Hna3
        · dsimp only [P_mid]
          isplitr; · iexact Hp3_i
          iframe Ho2_bot Ho3' Hc2 Hna2
      · dsimp only [P_tup]
        isplitr; · iexact Hp2
        isplitr; · iexact Hp3
        iframe Ho2 Ho3
    iintro ⟨#Hp2_t, #Hp3_t, Ho2, Ho3⟩
    iapply hlist_wp
    isplitr; · iexact Hp2_t
    isplitr; · iexact Hp3_t
    iframe Ho2 Ho3)
    ihave Hval_tup := hval_tup_ent $$ [Hown2 Hown3]
    · dsimp only [P_tup]
      isplitr; · iexact Hlp2_5
      isplitr; · iexact Hlp3_5
      iframe Hown2 Hown3
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hun0 Hown1 Htok0 HtokRet Hguard] Hval_tup
    iintro %mv_tup %ty_tup ⟨%mv2, %mv3, %⟨hmv_eq, hty_tup⟩, Hown2_bot, Hown3_bot, Hc2, Hc3, Hna2, Hna3⟩
    subst hmv_eq hty_tup
    have hrc0 := borrows_var0_concretizes ctx.κ hbundle hI0 hres0_inst
    have hrna0 := borrows_var0_evalOwnNoAddr ctx.κ hbundle hI0 hres0_inst
    ihave #Hvv2 := I.concretizes_valid v1 mv2 $$ Hc2
    ihave #Hvv3 := I.concretizes_valid v0 mv3 $$ Hc3
    ihave #Hvv_pair := borrows_val_valid_pair pc.env htup mv2 mv3 $$ Hvv2 Hvv3
    ihave Hconc_out := borrows_pair_concretizes_intro ctx.κ hbundle hsem1 hgp8 hI0 hres0_inst hres8_inst
      htup hct8 v1 v0 mv2 mv3 $$ [Hc2] [Hc3] Hvv_pair
    · rw [hrc0 v1 mv2]; iexact Hc2
    · rw [hrc0 v0 mv3]; iexact Hc3
    ihave Hna_out := borrows_pair_ownNoAddr_intro ctx.κ hbundle hsem1 hgp8 hI0 hres0_inst hres8_inst
      htup hct8 ci.γt hv1_ne hv1_no hv0_ne hv0_no $$ Hna2 Hna3
    isplitr; · ipureintro; exact ⟨rfl, borrows_widePtrWf, hwf8, hnsp8⟩
    isplitl [Hun0]; · iexact Hun0
    isplitr; · iexact Hvv_pair
    have hret_flag6 : (rvalueNeedsRetag (MiniRust.LLBC.Rvalue.Aggregate (.Adt llbcPairByValRef none none)
          [.Move { kind := .Local 2, ty := .TypeVar { depth := 0, id := 0 } },
           .Move { kind := .Local 3, ty := .TypeVar { depth := 0, id := 0 } }]) &&
        !tyDefinitelyNoRetag ctx.krate (.Adt llbcPairByValRef)) = true := by
      rw [show ctx.krate = borrowsCrate from rfl]; rfl
    rw [hret_flag6]; simp only [↓reduceIte]
    have htail6 : ∀ (st6 : AstState X86_64 ctx ci _), Thread.SameRuntime st5.th st6.th →
        alloc_info (T := X86_64) id3 .Stack ba3 sz0 al0 -∗
        alloc_info (T := X86_64) id2 .Stack ba2 sz0 al0 -∗
        alloc_info (T := X86_64) id1 .Stack p1.addr sz8 al8 -∗
        locOwn (GF := GF) ci.γf (.alloc id2) 0 .bot -∗
        locOwn (GF := GF) ci.γf (.alloc id3) 0 .bot -∗
        locOwn (GF := GF) ci.γf (.alloc id1) 8 (.tuple [.bot, .bot]) -∗
        stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz8 al8 -∗
        live_place_pts X86_64 pc.env (stackPlace id0 ret_ptr.addr) (.own 1) (.Tuple [mv2, mv3]) rty8.ty -∗
        concretizesPoly ctx.κ 8 (.tuple [v1, v0]) (.Tuple [mv2, mv3]) -∗
        ownValNoAddr ctx.κ ci.γt 8 (.tuple [v1, v0]) -∗
        AstRetToken ctx ci TermPost ((swapPairByValSpec pc sem κ Guard).Post ci.γt) -∗
        Guard v0 v1 -∗
        LAstWP ctx ci TermPost ci.entryMask
          [.StorageDead 3, .StorageDead 2, .Return] LAstPost.empty st6 := by
      intro st6 hst6
      iintro #Hinfo3' #Hinfo2' #Hinfo1' Hown2_bot Hown3_bot Hown1 Htok0 Hp0 Hconc_out Hna_out HtokRet Hguard
      rcases borrows_sameRuntime_frame hst6 hst5_th with ⟨fr6, hst6_th, hfn6, hloc6⟩
      have hlp3_6_ent : alloc_info (T := X86_64) id3 .Stack ba3 sz0 al0 ⊢@{IProp GF}
          localPlace X86_64 fr6 3 id3 ba3 rty0.ty sz0 al0 := by
        unfold localPlace; iintro H; isplitr
        · ipureintro; exact ⟨by rw [hfn6, hfn5, hfn3]; exact hmfn_l3, by rw [hloc6]; exact hloc3_5⟩
        · iexact H
      ihave #Hlp3_6 := hlp3_6_ent $$ Hinfo3'
      -- 7. StorageDead 3
      iapply (last_storageDead_uninit' (by rw [hctx_argc]; decide) (by rw [hctx_locs]; decide) hres0_inst hlay0')
      iintro %fr_sd3 %⟨hst_sd3, _, _⟩
      have hfr_sd3_eq : fr_sd3 = fr6 := by
        have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sd3.symm.trans hst6_th)
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
        exact hrev.1
      iexists id3, ba3
      isplitr; · rw [hfr_sd3_eq]; iexact Hlp3_6
      isplitl [Hown3_bot]; · iexact Hown3_bot
      iintro %locs7 %fr7 %st7 %⟨hrem3, _, _, hother7, hfn7, hloc7, hst7_th⟩
      have hlocs7_eq : locs7 = fr2.locals := by
        rw [hfr_sd3_eq, hloc6, hloc5, hloc3_ins, hfr_sl3_eq, hloc3_in] at hrem3
        have hg3_2 : fr2.locals.get ⟨mkName 3⟩ = none := by
          rw [hother2 ⟨mkName 3⟩ (by decide), hfr_sl2_eq]; exact hget3_none0
        rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr2.locals ⟨mkName 3⟩ _ hg3_2] at hrem3
        injection hrem3 with _ heq; exact heq.symm
      have hloc2_7 : fr7.locals.get ⟨mkName 2⟩ = some { addr := ba2, provenance := some (id2, ()) } := by
        rw [hloc7, hlocs7_eq]; exact hloc2_2
      have hlp2_7_ent : alloc_info (T := X86_64) id2 .Stack ba2 sz0 al0 ⊢@{IProp GF}
          localPlace X86_64 fr7 2 id2 ba2 rty0.ty sz0 al0 := by
        unfold localPlace; iintro H; isplitr
        · ipureintro; exact ⟨by rw [hfn7]; exact hmfn_l2, hloc2_7⟩
        · iexact H
      ihave #Hlp2_7 := hlp2_7_ent $$ Hinfo2'
      -- 8. StorageDead 2
      iapply (last_storageDead_uninit' (by rw [hctx_argc]; decide) (by rw [hctx_locs]; decide) hres0_inst hlay0')
      iintro %fr_sd2 %⟨hst_sd2, _, _⟩
      have hfr_sd2_eq : fr_sd2 = fr7 := by
        have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sd2.symm.trans hst7_th)
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
        exact hrev.1
      iexists id2, ba2
      isplitr; · rw [hfr_sd2_eq]; iexact Hlp2_7
      isplitl [Hown2_bot]; · iexact Hown2_bot
      iintro %locs8 %fr8 %st8 %⟨hrem2, _, _, hother8, hfn8, hloc8, hst8_th⟩
      have hlocs8_eq : locs8 = fr0.locals := by
        rw [hfr_sd2_eq, hloc7, hlocs7_eq, hloc2_ins, hfr_sl2_eq] at hrem2
        rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr0.locals ⟨mkName 2⟩ _ hget2_none] at hrem2
        injection hrem2 with _ heq; exact heq.symm
      have hloc1_8 : fr8.locals.get ⟨mkName 1⟩ = some { addr := p1.addr, provenance := some (id1, ()) } := by
        rw [hloc8, hlocs8_eq]; exact hloc1_get
      have hlp1_8_ent : alloc_info (T := X86_64) id1 .Stack p1.addr sz8 al8 ⊢@{IProp GF}
          localPlace X86_64 fr8 1 id1 p1.addr rty8.ty sz8 al8 := by
        unfold localPlace; iintro H; isplitr
        · ipureintro; exact ⟨by rw [hfn8]; exact hmfn_l1, hloc1_8⟩
        · iexact H
      ihave #Hlp1_8 := hlp1_8_ent $$ Hinfo1'
      iapply (last_lupd_to_local_slot_res fr8 1 id1 p1 rty8.ty sz8 al8 8 (.tuple [.bot, .bot])
        hprov1 hlay8_sz) $$ Hlp1_8 Hown1
      · iintro %rty_p1 %⟨hres_p1, hlay_p1⟩ Hown1_pl
        have hr_eq : rty_p1 = rty8 := by
          change ctx.κ.resolvePoly? 8 false = .ok rty_p1 at hres_p1
          rw [hres8_inst] at hres_p1; cases hres_p1; rfl
        subst hr_eq
        rw [hp1_eq, borrows_stackPlace_widen_eq]
        imodintro
        iapply (borrows_pair_ownPlace_to_uninit ctx.κ hbundle hsem1 hgp8 hI0 hres0_inst hres8_inst
          htup hwf8 hct8 ci.γt (stackPlace id1 p1.addr) hal_tup1
          (hal_pair (stackPlace id1 p1.addr) rfl hal1).2) $$ Hown1_pl
      iintro Hslot1
      -- 9. Return
      have hfr8_last : st8.th.stack.getLast? = some fr8 := by
        rw [hst8_th]; exact List.getLast?_concat
      have hperm_ret' : fr8.locals.entries.Perm ((ctx.mfn.ret, ret_ptr) :: [(⟨mkName 1⟩, p1)]) := by
        rw [hloc8, hlocs8_eq, hmfn_ret]; exact hperm0
      have hret_ty_wf : ci.callee_ret_ty.Wf X86_64 pc.env.prog := by rw [hret_ty_eq]; exact hwf8
      have hret_ty_lay : ci.callee_ret_ty.layout? X86_64 = some (.Sized sz8 al8) := by
        rw [hret_ty_eq]; exact hlay8_sz
      have hret_ty_nsp : ci.callee_ret_ty.hasNoSafePtrs = true := by rw [hret_ty_eq]; exact hnsp8
      iapply (last_return_entry (ctx := ctx) (ci := ci)
        (Post := (swapPairByValSpec pc sem κ Guard).Post ci.γt)
        fr8 hfr8_last ret_ptr (.Tuple [mv2, mv3]) id0 sz8 al8 [(⟨mkName 1⟩, p1)]
        hperm_ret' hprov0 hret_ty_lay hret_ty_wf hret_ty_nsp)
      isplitl [Htok0]; · iexact Htok0
      isplitl [Hp0]; · rw [hret_ty_eq, hret_eq, borrows_stackPlace_widen_eq]; iexact Hp0
      isplitl [Hslot1]
      · dsimp only [listSep]
        isplitl [Hslot1]
        · rw [hfn8]; iexact Hslot1
        · itrivial
      isplitl [HtokRet]; · iexact HtokRet
      iunfold swapPairByValSpec; dsimp only
      iexists v0, v1
      irevert Hconc_out Hna_out
      rw [show ctx.κ = κ from rfl]
      iintro Hconc_out Hna_out
      iframe Hconc_out Hna_out Hguard
    iintro Hp0
    isplit
    · iintro %thV %mmDV ⟨%hsr, %hpiDV⟩
      have hmmDV_eq : mmDV = .Local ⟨mkName 0⟩ := by cases hpiDV; rfl
      subst hmmDV_eq
      rcases hsr with ⟨cV, f1V, f2V, uV, h1V, h2V, hfnV, hlocV, _⟩
      rw [h1V, Thread.curFrame_append_singleton] at hfr5_cur
      cases hfr5_cur
      have hcurV : thV.curFrame = .ret f2V := by rw [h2V, Thread.curFrame_append_singleton]
      have hftyV : f2V.func.locals.get ⟨mkName 0⟩ = some rty8.ty := by rw [hfnV, hfn5, hfn3]; exact hmfn_l0
      have hgetV : f2V.locals.get ⟨mkName 0⟩ = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
        rw [hlocV]; exact hloc0_5
      ihave HlpV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        thV f2V 0 id0 ret_ptr.addr rty8.ty sz8 al8 hcurV $$ []
      · unfold localPlace; isplitr; · ipureintro; exact ⟨hftyV, hgetV⟩
        iexact Hinfo0
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
        [Hown2_bot Hown3_bot Hown1 Htok0 Hp0 Hconc_out Hna_out HtokRet Hguard] HlpV
      iintro %pV %tyV ⟨%hpV, %htyV⟩
      subst hpV htyV
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      isplitl [Hp0]; · iexact Hp0
      iintro Hp0' %st6 %hst6
      iapply (htail6 st6 hst6) $$ Hinfo3 Hinfo2 Hinfo1 Hown2_bot Hown3_bot Hown1 Htok0 Hp0' Hconc_out Hna_out HtokRet Hguard
    · iintro %lid %lty %_ %st6 %hst6
      iapply (htail6 st6 hst6) $$ Hinfo3 Hinfo2 Hinfo1 Hown2_bot Hown3_bot Hown1 Htok0 Hp0 Hconc_out Hna_out HtokRet Hguard
  · itrivial

end SwapPairByValVerify

end LLBC.Showcases.BorrowsAndLoops
