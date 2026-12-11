import Proofs.LLBC.Showcases.BorrowsAndLoopsPoly

/-!
# Showcase: Structured LLBC AST Verification of `borrows.llbc` — Part 2 (Polymorphic `swap_pair<T: Copy>` & Non-`u64` `Pair<bool>` Instantiations)

Companion module to `BorrowsAndLoopsPoly.lean` verifying:
- Section 1: Pure lowering, instantiation, and type-resolution helpers for `&mut Pair<T>` (`PolyTyId 9` / `10`), parameterized over arbitrary `(o : LayoutOracle)` and `(prog : Program)`
- Section 2: Polymorphic `swap_pair<T: Copy>(p: &mut Pair<T>)` (`fd 2`) verified 100% at the structured LLBC AST level (`LAstWP`) over arbitrary `(o : LayoutOracle)` and `pc.env.prog`
- Section 3: Extended oracle `oBool` (`Pair<bool>`) and concrete end-to-end non-`u64` (`T = bool`, `I = semTyInterp_bool pc`) instantiations `swapPairByValBool_lfn_spec` and `swapPairBool_lfn_spec`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases.BorrowsAndLoops

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt

/-! ## Section 1: AST Lowering & Helpers for `swap_pair<T: Copy>` -/

section PolyRefLoweringAndHelpers

private def swapPairSb : MiniRust.LLBC.StructuredBody :=
  swapPairFd.body.get (by unfold swapPairFd borrowsCrate; decide)

private theorem swapPair_noDrop :
    ∀ bid pbb, (bid, pbb) ∈ swapPairPf.blocks → isPolyDropTerm pbb.terminator = false := by
  intro bid pbb hm
  have hall : swapPairPf.blocks.all (fun p => !isPolyDropTerm p.2.terminator) = true := by decide
  simpa [Bool.not_eq_true'] using List.all_eq_true.mp hall (bid, pbb) hm

private def borrowsPairAdtDecl : PolyAdtDecl :=
  borrowsBundle.adts[1]'(by decide)

private theorem borrows_getPolyTy0 (o : LayoutOracle) :
    getPolyTy? { borrowsBundle with oracle := o } 0 = .ok (.TypeVar 0 0) := rfl

private theorem borrows_adt1_find (o : LayoutOracle) :
    findAdt? { borrowsBundle with oracle := o } 1 = .ok borrowsPairAdtDecl := rfl

private theorem borrows_adt1_fields : borrowsPairAdtDecl.kind = PolyAdtKind.Struct [0, 0] := rfl

private theorem borrows_adt1_notBox : borrowsPairAdtDecl.isBox = false := rfl

private theorem borrows_adt1_notUC : (borrowsPairAdtDecl.isUnsafeCell || borrowsPairAdtDecl.isUnsafePinned) = false := rfl

@[reducible] private def llbcPairCopyRef : MiniRust.LLBC.TypeDeclRef :=
  { id := 1
    generics :=
      { types := [.TypeVar { depth := 0, id := 0 }]
        constGenerics := []
        traitRefs :=
          [ { kind := .Clause { depth := 0, id := 0 }, traitDeclId := 0
              traitGenerics := { types := [.TypeVar { depth := 0, id := 0 }], constGenerics := [], traitRefs := [] } },
            { kind := .Clause { depth := 0, id := 2 }, traitDeclId := 1
              traitGenerics := { types := [.TypeVar { depth := 0, id := 0 }], constGenerics := [], traitRefs := [] } } ] } }

@[reducible] private def llbcRefMutPairCopyTy (reg : MiniRust.LLBC.Region := .Erased) : MiniRust.LLBC.Ty :=
  .Ref (.Adt llbcPairCopyRef) .Mut reg

@[reducible] private def llbcPairCopyPlace (n : Nat) (reg : MiniRust.LLBC.Region := .Erased) : MiniRust.LLBC.Place :=
  { kind := .Projection { kind := .Local n, ty := llbcRefMutPairCopyTy reg } .Deref, ty := .Adt llbcPairCopyRef }

@[reducible] private def llbcPairCopyFieldPlace (n i : Nat) (reg : MiniRust.LLBC.Region := .Erased) : MiniRust.LLBC.Place :=
  { kind := .Projection (llbcPairCopyPlace n reg) (.Field none i), ty := .TypeVar { depth := 0, id := 0 } }

private theorem borrows_tyLowers_refMutPairCopy {o : LayoutOracle} {reg : MiniRust.LLBC.Region} {pt : PolyTyId}
    (h : TyLowers borrowsCrate 8 { borrowsBundle with oracle := o } (llbcRefMutPairCopyTy reg) pt) :
    pt = 10 := by
  dsimp only [TyLowers, checkTyLowers] at h
  unfold checkTyLowersAux at h
  rcases pt with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · rfl
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · have hnone : ({ borrowsBundle with oracle := o } : PolyBundle).polyTypes[k + 22]? = none :=
      Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

private theorem borrows_rvalueInst_addrOf {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {monoEnv : MonoEnv}
    {mp : PolyPlaceExpr} {pt : PolyTyId} {mmV : ValueExpr}
    (hv : ValueInst X86_64 bundle prog tbl monoEnv (.AddrOf mp pt) mmV) :
    ∃ mmP ptrTy, mmV = .AddrOf mmP ptrTy ∧
      PlaceInstCore X86_64 bundle prog tbl monoEnv true mp mmP ∧
      resolvePolyTy? X86_64 bundle monoEnv pt = .ok (.Ptr ptrTy) := by
  cases hv with
  | addrOf _ _ mTarget mPtrTy hpl hres => exact ⟨mTarget, mPtrTy, rfl, hpl, hres⟩

private theorem borrows_placeInst_derefLocal {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {monoEnv : MonoEnv} {allowPo : Bool}
    {n : Nat} {pt : PolyTyId} {mmP : PlaceExpr}
    (hpl : PlaceInstCore X86_64 bundle prog tbl monoEnv allowPo
      (.Deref (.Load (.Local n)) pt) mmP) :
    ∃ mTy, mmP = .Deref (.Load (.Local ⟨mkName n⟩)) mTy ∧
      (if allowPo then (resolvePoly? X86_64 bundle monoEnv pt true).map (·.ty)
       else resolvePolyTy? X86_64 bundle monoEnv pt) = .ok mTy := by
  cases hpl with
  | deref _ _ mmOp mTy hvi hres =>
    rw [borrows_valueInst_loadLocal hvi]
    exact ⟨mTy, rfl, hres⟩

private theorem borrows_placeInst_fieldDerefLocal {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {monoEnv : MonoEnv} {allowPo : Bool}
    {n i : Nat} {pt : PolyTyId} {mmP : PlaceExpr}
    (hpl : PlaceInstCore X86_64 bundle prog tbl monoEnv allowPo
      (.Field (.Deref (.Load (.Local n)) pt) i) mmP) :
    ∃ mTy, mmP = .Field (.Deref (.Load (.Local ⟨mkName n⟩)) mTy) (Int.ofNat i) ∧
      (if allowPo then (resolvePoly? X86_64 bundle monoEnv pt true).map (·.ty)
       else resolvePolyTy? X86_64 bundle monoEnv pt) = .ok mTy := by
  cases hpl with
  | field _ _ mRoot hr =>
    obtain ⟨mTy, rfl, hres⟩ := borrows_placeInst_derefLocal hr
    exact ⟨mTy, rfl, hres⟩

private theorem borrows_getPolyTy9 (o : LayoutOracle) :
    getPolyTy? { borrowsBundle with oracle := o } 9 = .ok (.Adt 1 [0] [] [5, 7]) := rfl

private theorem borrows_getPolyTy10 (o : LayoutOracle) :
    getPolyTy? { borrowsBundle with oracle := o } 10 = .ok (.Ref .Mutable 9) := rfl

private theorem borrows_resolveTraitRefWithParents_fuel_eq (o : LayoutOracle) (env : MonoEnv) (tid : TraitRefId)
    (htid : tid = 5 ∨ tid = 7) (n m : Nat) :
    resolveTraitRefWithParents? X86_64 { borrowsBundle with oracle := o } env tid (n + 1) =
      resolveTraitRefWithParents? X86_64 { borrowsBundle with oracle := o } env tid (m + 1) := by
  rcases htid with rfl | rfl
  · unfold resolveTraitRefWithParents?
    have h5 : getTraitRefDef? { borrowsBundle with oracle := o } 5 = Except.ok (.Clause 0 0 0) := rfl
    rw [h5]; rfl
  · unfold resolveTraitRefWithParents?
    have h7 : getTraitRefDef? { borrowsBundle with oracle := o } 7 = Except.ok (.Clause 0 2 1) := rfl
    rw [h7]; rfl

private theorem borrows_resolvePoly9_pointee_eq (o : LayoutOracle)
    (env : MonoEnv) {rty9 rty9_po : ResolvedTy}
    (hres9 : MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env 9 false 64 = .ok rty9)
    (hres9_po : MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env 9 true 63 false = .ok rty9_po) :
    rty9_po.ty = rty9.ty ∧ rty9_po.pointee = rty9.pointee := by
  have h5_62 : resolveTraitRefWithParents? X86_64 { borrowsBundle with oracle := o } env 5 62 =
      resolveTraitRefWithParents? X86_64 { borrowsBundle with oracle := o } env 5 63 :=
    borrows_resolveTraitRefWithParents_fuel_eq o env 5 (Or.inl rfl) 61 62
  have h7_62 : resolveTraitRefWithParents? X86_64 { borrowsBundle with oracle := o } env 7 62 =
      resolveTraitRefWithParents? X86_64 { borrowsBundle with oracle := o } env 7 63 :=
    borrows_resolveTraitRefWithParents_fuel_eq o env 7 (Or.inr rfl) 61 62
  have hns0_f : (true && ({ borrowsBundle with oracle := o } : PolyBundle).hasPointeeOnly &&
      adtUsesTypeVarByValue { borrowsBundle with oracle := o } borrowsPairAdtDecl 0 64 true) = false := rfl
  have hbv0_f : (false || !adtUsesTypeVarByValue { borrowsBundle with oracle := o } borrowsPairAdtDecl 0) = false := rfl
  have hbv0_t : (true || !adtUsesTypeVarByValue { borrowsBundle with oracle := o } borrowsPairAdtDecl 0) = true := rfl
  unfold MiniRust.Poly.resolvePoly? at hres9 hres9_po
  rw [borrows_getPolyTy9 o] at hres9 hres9_po
  simp only [bind, Except.bind, Pure.pure, Except.pure, borrows_adt1_find o,
    List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil] at hres9 hres9_po
  rw [hns0_f, hbv0_f] at hres9
  rw [hbv0_t, Bool.false_and] at hres9_po
  cases h0_arg : env.tyArgs[0]? with
  | none =>
    have h0_none : MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env 0 false 63 false true =
        throw (toString "missing TypeVar " ++ toString 0 ++ toString " in env") := by
      unfold MiniRust.Poly.resolvePoly?; rw [borrows_getPolyTy0 o]; dsimp only [bind, Except.bind]
      rw [h0_arg]; rfl
    rw [h0_none] at hres9; cases hres9
  | some r0 =>
    cases hpo_r : r0.isPointeeOnly with
    | true =>
      have h0_err : MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env 0 false 63 false true =
          Except.error "type variable 0 bound to pointee-only placeholder cannot be used by value" := by
        unfold MiniRust.Poly.resolvePoly?; rw [borrows_getPolyTy0 o]
        simp [bind, Except.bind, h0_arg, hpo_r, throw, throwThe, MonadExceptOf.throw]; rfl
      rw [h0_err] at hres9
      by_cases hcond :
          ("type variable 0 bound to pointee-only placeholder cannot be used by value".startsWith
              "LayoutOracle missing entry" ||
            "type variable 0 bound to pointee-only placeholder cannot be used by value".startsWith
              "LayoutOracle entry for Adt ") = true
      · simp only [hcond, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hres9
        split at hres9
        · cases hres9
        · rename_i _ hv
          split at hv <;> (first | cases hv | (rename_i hinner; split at hinner <;> cases hinner))
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hres9
        cases hres9
    | false =>
      let r0' : ResolvedTy := {
        ty := r0.ty, pointee := r0.pointee, isPointeeOnly := false,
        nicheTree := r0.nicheTree, isCycleStub := r0.isCycleStub, poTree := .plain,
        dynAssocs := r0.dynAssocs, dynAssocDestructs := r0.dynAssocDestructs,
        dynAssocArgKeys := r0.dynAssocArgKeys, dynAssocValKeys := r0.dynAssocValKeys,
        nominalKey := r0.nominalKey, rawUnpin? := r0.rawUnpin?, rawUnsafeUnpin? := r0.rawUnsafeUnpin? }
      have h0_val : ∀ a,
          MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env 0 a 63 false true = .ok r0' ∧
          MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } env 0 a 62 false true = .ok r0' := by
        intro a; constructor <;> (
          unfold MiniRust.Poly.resolvePoly?; rw [borrows_getPolyTy0 o]
          simp [bind, Except.bind, Pure.pure, Except.pure, h0_arg, hpo_r, r0'])
      rw [(h0_val false).1] at hres9
      rw [(h0_val true).2, h5_62, h7_62] at hres9_po
      dsimp only at hres9 hres9_po
      cases ht5 : resolveTraitRefWithParents? X86_64 { borrowsBundle with oracle := o } env 5 63 with
      | error e => rw [ht5] at hres9; cases hres9
      | ok t5 =>
        rw [ht5] at hres9 hres9_po; dsimp only at hres9 hres9_po
        cases ht7 : resolveTraitRefWithParents? X86_64 { borrowsBundle with oracle := o } env 7 63 with
        | error e => rw [ht7] at hres9; cases hres9
        | ok t7 =>
          rw [ht7] at hres9 hres9_po
          have hkind1 : borrowsPairAdtDecl.kind = .Struct [0, 0] := rfl
          rw [hkind1] at hres9 hres9_po
          have hchkS : Bool.and (Bool.and (!borrowsPairAdtDecl.isPhantomPinned) (!borrowsPairAdtDecl.isUnsafePinned))
              (Bool.or (Bool.or (borrowsPairAdtDecl.unpinRule == .Unknown)
                (borrowsPairAdtDecl.unsafeUnpinRule == .Unknown))
                (Bool.and (!false) (borrowsPairAdtDecl.freezeRule == .Unknown))) = false := rfl
          simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil,
            hchkS, Bool.false_eq_true, ↓reduceIte] at hres9 hres9_po
          cases he : o.lookup? 1 [r0'.ty] [] [r0'.pointee] [t5.1, t7.1]
              [r0'.isPointeeOnly] (normNicheTrees [r0'.nicheTree]) (normDynAssocs [r0'.dynAssocs])
              (normDynAssocArgKeysList [r0'.dynAssocArgKeys]) [r0'.dynAssocValKeys] [r0'.nominalKey]
              (normRawMarkers [r0'.rawMarkersOpt]) with
          | none =>
            exfalso
            rw [he] at hres9; dsimp only at hres9
            revert hres9; intro hres9
            repeat (
              first
              | cases hres9
              | split at hres9)
          | some entry =>
            rw [he] at hres9 hres9_po
            dsimp only at hres9 hres9_po
            cases hpoe : entry.pointeeOnly with
            | true => simp [hpoe, throw, throwThe, MonadExceptOf.throw] at hres9
            | false =>
              simp only [hpoe, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hres9 hres9_po
              cases hpi : entry.pointeeInfo with
              | none => rw [hpi] at hres9; cases hres9
              | some pi =>
                simp only [hpi, Bool.not_false, Bool.not_true, Bool.and_false,
                  Bool.false_or, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                  List.zipIdx_cons, List.zipIdx_nil, List.any_cons, List.any_nil,
                  bne_self_eq_false, r0'] at hres9 hres9_po
                injection hres9 with heq9; injection hres9_po with heq9_po
                rw [← heq9, ← heq9_po]; exact ⟨rfl, rfl⟩

private theorem borrows_resolve_refMut9 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    {rty9 rty10 : ResolvedTy} {sz9 : Size} {al9 : Align}
    (hpt9 : rty9.pointee.layout = .Sized sz9 al9)
    (hres9 : κ.resolvePoly? 9 false = .ok rty9)
    (hres10 : κ.resolvePoly? 10 false = .ok rty10) :
    rty10.ty = .Ptr (.Ref .Mutable rty9.pointee) ∧
      rty10.pointee.layout = .Sized sz8 al8 ∧
      rty10.pointee.freeze = true ∧
      rty10.ty.Wf X86_64 pc.env.prog := by
  have hres10' : MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } κ.monoEnv 10 false 64 = .ok rty10 := by
    rw [← hbundle]; exact hres10
  unfold MiniRust.Poly.resolvePoly? at hres10'
  rw [borrows_getPolyTy10 o] at hres10'
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hres10'
  split at hres10'
  · cases hres10'
  · rename_i rty9_po h9
    have hres9' : MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } κ.monoEnv 9 false 64 = .ok rty9 := by
      rw [← hbundle]; exact hres9
    have heq := borrows_resolvePoly9_pointee_eq o κ.monoEnv hres9' h9
    have hpt9_po : rty9_po.pointee.layout = .Sized sz9 al9 := heq.2 ▸ hpt9
    have hpt_eq : rty9_po.pointee =
        { layout := .Sized sz9 al9,
          inhabited := rty9_po.pointee.inhabited,
          unsafe_cells := rty9_po.pointee.unsafe_cells,
          freeze := rty9_po.pointee.freeze,
          unpin := rty9_po.pointee.unpin } := by
      cases h : rty9_po.pointee
      rw [h] at hpt9_po; dsimp at hpt9_po; subst hpt9_po; rfl
    have hsr :
        MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } κ.monoEnv 10 false 64 = .ok
          { ty := .Ptr (.Ref .Mutable {
              layout := .Sized sz9 al9,
              inhabited := rty9_po.pointee.inhabited,
              unsafe_cells := rty9_po.pointee.unsafe_cells,
              freeze := rty9_po.pointee.freeze,
              unpin := rty9_po.pointee.unpin }),
            pointee := {
              layout := .Sized sz8 al8,
              inhabited := rty9_po.pointee.inhabited, unsafe_cells := .Sized [], freeze := true, unpin := true
            },
            isCycleStub := rty9_po.isCycleStub,
            nominalKey := .ref .Mutable rty9_po.nominalKey } := by
      unfold MiniRust.Poly.resolvePoly?
      rw [borrows_getPolyTy10 o]
      simp only [bind, Except.bind, Pure.pure, Except.pure, h9]
      rw [hpt_eq]
      rfl
    rw [← hpt_eq] at hsr
    have hwf10 : rty10.ty.Wf X86_64 pc.env.prog := by
      have hr10_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ 10) false 64 = .ok rty10 :=
        (TyApp.resolve?_ofPoly pc κ 10 false 64).trans hres10
      exact (TyApp.resolve?_wf pc κ (TyApp.traitRefsWf_ofPoly κ 10) hr10_app).1
    have hr10_eq : MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := o } κ.monoEnv 10 false 64 = .ok rty10 := by
      rw [← hbundle]; exact hres10
    rw [hsr] at hr10_eq
    injection hr10_eq with hr10_val
    exact ⟨by rw [← hr10_val, heq.2], by rw [← hr10_val], by rw [← hr10_val], hwf10⟩

private theorem borrows_concretizes_refMut9 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    {rty10 : ResolvedTy}
    (hres10 : κ.resolvePoly? 10 false = .ok rty10)
    (ℓ : Loan) (v_in : LLBCVal) (mv : MrValue) :
    concretizesPoly κ 10 (.borrowMut ℓ v_in) mv =
      iprop(∃ p' : MrPlace, ⌜mv = .Ptr p'.ptr⌝ ∗ (ℓ ↦addr p') ∗
        val_valid X86_64 pc.env (.Ptr p'.ptr) rty10.ty) := by
  have hgp10 : getPolyTy? pc.bundle 10 = .ok (.Ref .Mutable 9) := by rw [hbundle]; exact borrows_getPolyTy10 o
  have hres10_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ 10) false 64 = .ok rty10 :=
    (TyApp.resolve?_ofPoly pc κ 10 false 64).trans hres10
  have hrl0 := resolveList?_ofPoly_base κ (T := X86_64) (pc := pc) 64
  have htrs0 := resolveTraitArgs?_ofPoly_clause κ (T := X86_64) (pc := pc)
  unfold concretizesPoly TyApp.ofPoly
  rw [concretizesApp_poly]
  unfold concretizesPolyApp
  dsimp only [TyApp.ofPoly] at hres10_app
  dsimp only [TyApp.polyWith_true]
  rw [hres10_app, hrl0, htrs0, hgp10]

end PolyRefLoweringAndHelpers

/-! ## Section 2: AST-Level Verification of Polymorphic `swap_pair<T: Copy>` -/

section SwapPairVerify

open MiniRust.LLBC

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

private theorem borrows_lplace_field_borrowMutPair {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    (hFuel : BundleFuelStable X86_64 pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    (_hsem1 : sem.adtEnv 1 = none)
    {I : SemTyInterp X86_64 GF pc} (_hI0 : ctx.κ.tyArgs[0]? = some I)
    {rty0 rty9 rty10 : ResolvedTy}
    (_hres0 : ctx.κ.resolvePoly? 0 false = .ok rty0)
    (hres9 : ctx.κ.resolvePoly? 9 false = .ok rty9)
    (hres10 : ctx.κ.resolvePoly? 10 false = .ok rty10)
    {off0 off1 : Offset} {head : TupleHeadLayout}
    (htup : rty9.ty = .Tuple [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head none)
    {sz0 sz9 : Size} {al0 al9 : Align}
    (hlay0 : I.resolvedTy.ty.layout? X86_64 = some (.Sized sz0 al0))
    (hlay9 : rty9.ty.layout? X86_64 = some (.Sized sz9 al9))
    (hpt9 : rty9.pointee.layout = .Sized sz9 al9)
    (hsz9_inb : SpecInt.inBounds sz9.bytes .Signed (Target.ptrSize X86_64) = true)
    (hfr9 : rty9.pointee.freeze = true)
    (st : Thread (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64)) (hst_fr : st.curFrame = .ret fr)
    (id1 : AllocId) (ba1 : Address)
    (ℓ : Loan) (p_target : MrPlace)
    (hal9_target : p_target.aligned = true ∧ p_target.ptr.metadata = none ∧
      al9.isAligned p_target.ptr.thin_pointer.addr = true)
    (hbaT_inb : SpecInt.inBounds (p_target.ptr.thin_pointer.addr + sz9.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (hbaT_pos : 0 < p_target.ptr.thin_pointer.addr)
    (i : Nat) {offi : Offset}
    (hi : i = 0 ∨ i = 1)
    (hsfi : ([(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] : List (Offset × _root_.MiniRust.Ty))[i]? = some (offi, I.resolvedTy.ty))
    (hoff_le : offi ≤ sz9)
    (v0 v1 : LLBCVal)
    (hv0_ok : v0 ≠ .bot ∧ v0.hasOuterLoan = false ∧ v0.hasNoBot = true ∧ v0.hasNoOuterUnsafeCell = true ∧
      (I.resolvedTy.pointee.freeze = true ∨ v0.hasNoOuterAdt = true))
    (hv1_ok : v1 ≠ .bot ∧ v1.hasOuterLoan = false ∧ v1.hasNoBot = true ∧ v1.hasNoOuterUnsafeCell = true ∧
      (I.resolvedTy.pointee.freeze = true ∨ v1.hasNoOuterAdt = true)) :
    localPlace X86_64 fr 1 id1 ba1 rty10.ty sz8 al8 -∗
    alloc_info (T := X86_64) id1 .Stack ba1 sz8 al8 -∗
    (ℓ ↦addr p_target) -∗
    live_place_inbounds X86_64 p_target sz9 -∗
    locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1])) -∗
    LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st
      (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) rty9.ty) (Int.ofNat i))
      (fun p' ty' => iprop(⌜p' = placeOffset p_target offi ∧ ty' = I.resolvedTy.ty⌝ ∗
        locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1])))) := by
  have ⟨hr10_ty, _, _, hwf10⟩ := borrows_resolve_refMut9 ctx.κ hbundle hpt9 hres9 hres10
  have hgp10 : getPolyTy? pc.bundle 10 = .ok (.Ref .Mutable 9) := by rw [hbundle]; exact borrows_getPolyTy10 o
  have htr9 : TyApp.TraitRefsWf X86_64 pc.env.prog (TyApp.ofPoly ctx.κ 9) := TyApp.traitRefsWf_ofPoly ctx.κ 9
  have hnc9 : TyAppNoCycleStubs (TyApp.ofPoly ctx.κ 9) := tyAppNoCycleStubs_ofPoly ctx.κ 9
  have hres9_app : TyApp.resolve? X86_64 pc ctx.κ (TyApp.ofPoly ctx.κ 9) false 64 = .ok rty9 :=
    (TyApp.resolve?_ofPoly pc ctx.κ 9 false 64).trans hres9
  have hpt9_sz : rty9.pointee.layout.isSized = true := by rw [hpt9]; rfl
  have hpair_ok : (LLBCVal.tuple [v0, v1]).hasOuterLoan = false ∧
      (LLBCVal.tuple [v0, v1]).hasNoBot = true ∧
      (LLBCVal.tuple [v0, v1]).hasNoOuterUnsafeCell = true ∧
      (rty9.pointee.freeze = true ∨ (LLBCVal.tuple [v0, v1]).hasNoOuterAdt = true) := by
    refine ⟨?_, ?_, ?_, Or.inl hfr9⟩
    · simp [LLBCVal.hasOuterLoan, hv0_ok.2.1, hv1_ok.2.1]
    · simp [LLBCVal.hasNoBot, hv0_ok.2.2.1, hv1_ok.2.2.1]
    · simp [LLBCVal.hasNoOuterUnsafeCell, hv0_ok.2.2.2.1, hv1_ok.2.2.2.1]
  have hiff9 := evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf ctx.κ htr9 hnc9 hres9_app hpt9_sz
    ci.γt p_target (.tuple [v0, v1]) hpair_ok.1 hpair_ok.2.1 hpair_ok.2.2.1 hpair_ok.2.2.2
  have hsafe10 : (PtrType.Ref .Mutable rty9.pointee).safePointee = some rty9.pointee := rfl
  have hpsz9 : pc.env.computeSize rty9.pointee.layout p_target.ptr.metadata = .ret sz9 := by
    rw [hal9_target.2.1, hpt9]; rfl
  have hpal9 : pc.env.computeAlign rty9.pointee.layout p_target.ptr.metadata = .ret al9 := by
    rw [hal9_target.2.1, hpt9]; rfl
  have hlay9_ret : rty9.ty.layout X86_64 = .ret (.Sized sz9 al9) :=
    Ty.layout_eq_ret_of_layout? X86_64 rty9.ty (.Sized sz9 al9) hlay9
  have htal9 : pc.env.computeAlign (.Sized sz9 al9) p_target.ptr.metadata = .ret al9 := by
    rw [hal9_target.2.1]; rfl
  have hi_lt : (Int.ofNat i) < SpecList.len [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] := by
    rw [show SpecList.len [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] = (2 : Int) from rfl]
    rcases hi with rfl | rfl <;> decide
  have hidxM : SpecList.indexAtM [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] (Int.ofNat i) =
      .ret (offi, I.resolvedTy.ty) := by
    rcases hi with rfl | rfl <;> simp at hsfi <;> subst hsfi <;> rfl
  have hle_bytes : offi.bytes ≤ sz9.bytes := by unfold Size.bytes; exact Int.ofNat_le.mpr hoff_le
  have hinb_off : SpecInt.inBounds offi.bytes .Signed (Target.ptrSize X86_64) = true :=
    borrows_inBounds_signed_le_ptrSize (Int.natCast_nonneg _) hle_bytes hsz9_inb
  have hinb_sum : SpecInt.inBounds (p_target.ptr.thin_pointer.addr + offi.bytes) .Unsigned (Target.ptrSize X86_64) = true :=
    borrows_inBounds_unsigned_le_ptrSize
      (Int.add_nonneg (Int.le_of_lt hbaT_pos) (Int.natCast_nonneg _))
      (Int.add_le_add_left hle_bytes _) hbaT_inb
  have hp_eq : ({ ptr := p_target.ptr, aligned := al9.isAligned p_target.ptr.thin_pointer.addr } : MrPlace) = p_target := by
    rcases p_target with ⟨ptr, b⟩
    dsimp only at hal9_target ⊢
    rw [hal9_target.1, hal9_target.2.2]
  have hloc1_eq : localPlace (GF := GF) X86_64 fr 1 id1 ba1 rty10.ty sz8 al8 =
      iprop(⌜fr.func.locals.get ⟨mkName 1⟩ = some rty10.ty ∧
          fr.locals.get ⟨mkName 1⟩ = some { addr := ba1, provenance := some (id1, ()) }⌝ ∗
        alloc_info (T := X86_64) id1 .Stack ba1 sz8 al8) := by
    unfold localPlace; rfl
  unfold LPlaceWP
  iintro #Hlp1 #Hinfo1 #Haddr #Hinb9 Hown1 Hf Hp
  ihave #Hlp1_cp := Hlp1
  irevert Hlp1_cp; rw [hloc1_eq]; iintro ⟨⟨%hfty1, %hget1⟩, _⟩
  iapply (IrisITree.fupd_wpi _).mpr
  imod LLBCFrame.loc_acc ctx.κ ci.γt ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1])) $$ Hown1 Hf with ⟨Hcell, Hreframe⟩
  have hown_rw10 : (evalTyAppPreds ctx.κ (TyApp.ofPoly ctx.κ 10)).ownPlace ci.γt (stackPlace id1 ba1)
      (.borrowMut ℓ (.tuple [v0, v1])) =
      ownValPlace ctx.κ ci.γt (stackPlace id1 ba1) 10 (.borrowMut ℓ (.tuple [v0, v1])) := rfl
  have hown_rw9 : (evalTyAppPreds ctx.κ (TyApp.ofPoly ctx.κ 9)).ownPlace ci.γt p_target (.tuple [v0, v1]) =
      ownValPlace ctx.κ ci.γt p_target 9 (.tuple [v0, v1]) := rfl
  icases locCells_stack_hole_acc ctx.κ ci.γt $$ Hinfo1 [] Hcell with ⟨Hpl10, Hcell_back⟩
  · iapply HasHolePlace_nil
  irevert Hpl10; rw [hown_rw10]; iintro Hpl10
  icases ownValPlace_borrowMut_focus ctx.κ hres10 hgp10 ci.γt (stackPlace id1 ba1) ℓ (.tuple [v0, v1]) $$ Hpl10 with
    ⟨%p_mid, Hpts1, #Haddr_mid, Hpl_mid, Hbm_back⟩
  icases loanAddrTok_agree_wand (GF := GF) $$ Haddr Haddr_mid with %hp_mid_eq
  subst p_mid
  irevert Hpl_mid; rw [← hown_rw9]; iintro Hpl_mid
  icases hiff9.mp $$ Hpl_mid with ⟨%mv_p, Hpts_p, #Hc_p, Hna_p⟩
  let R_rest : IProp GF := iprop(NaPool ci.γt F ∗
    live_place_inbounds X86_64 p_target sz9 ∗
    concretizesApp ctx.κ (TyApp.ofPoly ctx.κ 9) (.tuple [v0, v1]) mv_p ∗
    (evalTyAppPreds ctx.κ (TyApp.ofPoly ctx.κ 9)).ownNoAddr ci.γt (.tuple [v0, v1]) ∗
    (∀ u, live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Ptr p_target.ptr) rty10.ty -∗
      ownValPlace ctx.κ ci.γt p_target 9 u -∗
      ownValPlace ctx.κ ci.γt (stackPlace id1 ba1) 10 (.borrowMut ℓ u)) ∗
    (∀ v', locCells ctx.κ ci.γt (.alloc id1) { pty := 10, val := v' } ==∗
      LLBCFrame ctx.κ ci.γt ci.γf ∗ locOwn (GF := GF) ci.γf (.alloc id1) 10 v') ∗
    (∀ u v_loc', ⌜setHole (.borrowMut ℓ (.tuple [v0, v1])) [] u = some v_loc'⌝ -∗
      (evalTyAppPreds ctx.κ (TyApp.ofPoly ctx.κ 10)).ownPlace ci.γt (stackPlace id1 ba1) u -∗
      locCells ctx.κ ci.γt (.alloc id1) { pty := 10, val := v_loc' }))
  iapply (wpi_fupd _).mpr
  iapply (iwp_evalPlace_field (threadWP pc.env TermPost) NoErrPost ci.tid (Ms := ⊤) st pc.env
    (.Deref (.Load (.Local ⟨mkName 1⟩)) rty9.ty) (Int.ofNat i)
    (fun ((p, mty), th1) => iprop(|={⊤}=> ⌜th1 = st⌝ ∗ LLBCFrame ctx.κ ci.γt ci.γf ∗ NaPool ci.γt F ∗
      ⌜p = placeOffset p_target offi ∧ mty = I.resolvedTy.ty⌝ ∗
      locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1]))))
    iprop(R_rest ∗
      live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Ptr p_target.ptr) rty10.ty ∗
      live_place_pts X86_64 pc.env p_target (.own 1) mv_p rty9.ty)
    ?_) $$ [Hp Hinb9 Hpts1 Hpts_p Hna_p Hbm_back Hreframe Hcell_back]
  · iintro ⟨HR, Hpts1', Hpts_p'⟩
    iapply (iwp_evalPlace_deref_safe_live (threadWP pc.env TermPost) NoErrPost ci.tid (Ms := ⊤) st pc.env
      (.Load (.Local ⟨mkName 1⟩)) rty9.ty _
      iprop(R_rest ∗
        live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Ptr p_target.ptr) rty10.ty ∗
        live_place_pts X86_64 pc.env p_target (.own 1) mv_p rty9.ty)
      ?_) $$ [HR Hpts1' Hpts_p']
    · iintro ⟨HR', Hpts1'', Hpts_p''⟩
      iapply (iwp_evalValue_load_live (threadWP pc.env TermPost) NoErrPost ci.tid st pc.env
        (.Local ⟨mkName 1⟩) _
        iprop(R_rest ∗
          live_place_pts X86_64 pc.env (stackPlace id1 ba1) (.own 1) (.Ptr p_target.ptr) rty10.ty ∗
          live_place_pts X86_64 pc.env p_target (.own 1) mv_p rty9.ty)
        ?_) $$ [HR' Hpts1'' Hpts_p'']
      · iintro ⟨HR'', Hpts1''', Hpts_p'''⟩
        ihave Hloc := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost ci.tid (Ms := ⊤) st pc.env
          ⟨mkName 1⟩ fr rty10.ty { addr := ba1, provenance := some (id1, ()) } hst_fr hfty1 hget1 $$ []
        · istart; itrivial
        iapply wpi_wand $$ Hloc [HR'' Hpts1''' Hpts_p''']
        iintro %res %hres; subst hres
        iexists (.own 1), (.Ptr p_target.ptr),
          iprop(R_rest ∗ live_place_pts X86_64 pc.env p_target (.own 1) mv_p rty9.ty)
        isplitr
        · ipureintro; refine ⟨hwf10, ?_⟩
          iintro ⟨HR_v, Hpts_p_v⟩
          icases HR_v with ⟨Hp_v, #Hinb_v, HR_rest⟩
          conv in (pc.env.checkValueDerefLang _ _) => rw [hr10_ty]
          ihave Hcd := iwp_checkValueDerefLang_ptr_live (threadWP pc.env TermPost) NoErrPost ci.tid
            pc.env p_target (.own 1) mv_p rty9.ty (.Ref .Mutable rty9.pointee) rty9.pointee sz9 al9
            hsafe10 hpsz9 hlay9 $$ [Hpts_p_v]
          · iframe Hpts_p_v Hinb_v
          iapply wpi_wand $$ Hcd [Hp_v HR_rest]
          iintro %u Hpts_p_out; cases u
          isplitr [Hpts_p_out]
          · dsimp only [R_rest]; iframe Hp_v Hinb_v HR_rest
          · iexact Hpts_p_out
        isplitl [Hpts1''']; · irevert Hpts1'''; dsimp only [stackPlace]; iintro Hpts1'''; iexact Hpts1'''
        isplitl [HR'' Hpts_p''']; · iframe HR'' Hpts_p'''
        iintro ⟨Hpts1_out, ⟨HR_out, Hpts_p_out⟩⟩
        icases HR_out with ⟨Hp', #Hinb9', #Hc_p', Hna_p_out, Hbm_back', Hreframe', Hcell_back'⟩
        iexists p_target.ptr, (.Ref .Mutable rty9.pointee), rty9.pointee, al9, sz9, (.Sized sz9 al9), al9,
          (.own 1), mv_p, rty9.ty, al9
        isplitr
        · ipureintro
          exact ⟨rfl, hr10_ty, hsafe10, hpal9, hal9_target.2.2, hpsz9, hlay9_ret, htal9, hlay9⟩
        rw [hp_eq]
        isplitl [Hpts_p_out]; · iexact Hpts_p_out
        isplitr; · iexact Hinb9'
        iintro Hpts_p_back
        icases ptr_inbounds_alive_of_live_place_pts_sized pc.env p_target (.own 1) mv_p rty9.ty sz9 al9 hlay9 $$
          [Hpts_p_back] with ⟨%dq_f, Hpi_sz9, Hpi_sz9_back⟩
        · iframe Hpts_p_back Hinb9'
        icases ptr_inbounds_alive_shrink p_target.ptr.thin_pointer offi.bytes sz9.bytes dq_f
          (Int.natCast_nonneg _) hle_bytes $$ Hpi_sz9 with ⟨Hpi_offi, Hpi_offi_back⟩
        iexists [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)], head, none, offi, I.resolvedTy.ty,
          (.Sized sz9 al9), sz9, (.Sized sz0 al0), dq_f
        isplitr
        · ipureintro
          exact ⟨htup, Int.natCast_nonneg i, hi_lt, hidxM, hlay9_ret, (by rw [hal9_target.2.1]; rfl), hoff_le,
            Ty.layout_eq_ret_of_layout? X86_64 I.resolvedTy.ty (.Sized sz0 al0) hlay0,
            hinb_off, hinb_sum⟩
        isplitl [Hpi_offi]; · iexact Hpi_offi
        iintro Hpi_out
        have hns_f : (!LayoutStrategy.isSized (LayoutStrategy.Sized sz0 al0)) = false := rfl
        simp only [hns_f, Bool.false_eq_true, ↓reduceIte]
        ihave Hpi_sz9' := Hpi_offi_back $$ Hpi_out
        ihave Hpts_p_done := Hpi_sz9_back $$ Hpi_sz9'
        ihave Hpl_mid' := hiff9.mpr $$ [Hpts_p_done Hna_p_out]
        · iexists mv_p; iframe Hpts_p_done Hc_p' Hna_p_out
        irevert Hpl_mid'; rw [hown_rw9]; iintro Hpl_mid'
        irevert Hpts1_out
        rw [borrows_stackPlace_widen_eq]
        iintro Hpts1_out
        ihave Hpl10' := Hbm_back' $$ %(.tuple [v0, v1]) Hpts1_out Hpl_mid'
        irevert Hpl10'; rw [← hown_rw10]; iintro Hpl10'
        ihave Hcell' := Hcell_back' $$ %(.borrowMut ℓ (.tuple [v0, v1])) %(.borrowMut ℓ (.tuple [v0, v1])) [] Hpl10'
        · ipureintro; rfl
        imod Hreframe' $$ %(.borrowMut ℓ (.tuple [v0, v1])) Hcell' with ⟨Hf'', Hown1''⟩
        imodintro
        isplitr; · ipureintro; trivial
        iframe Hf'' Hp'
        isplitr; · ipureintro; exact ⟨rfl, trivial⟩
        iexact Hown1''
      · iframe HR' Hpts1'' Hpts_p''
    · iframe HR Hpts1' Hpts_p'
  · isplitl [Hp Hna_p Hbm_back Hreframe Hcell_back]
    · dsimp only [R_rest]; iframe Hp Hinb9 Hc_p Hna_p Hbm_back Hreframe Hcell_back
    · iframe Hpts1 Hpts_p

private theorem borrows_hasHolePlace_borrowMutPair_field {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    (hsem1 : sem.adtEnv 1 = none)
    {I : SemTyInterp X86_64 GF pc} (_hI0 : κ.tyArgs[0]? = some I)
    {rty0 rty9 rty10 : ResolvedTy}
    (_hres0 : κ.resolvePoly? 0 false = .ok rty0)
    (hres9 : κ.resolvePoly? 9 false = .ok rty9)
    (hres10 : κ.resolvePoly? 10 false = .ok rty10)
    {off0 off1 : Offset} {head : TupleHeadLayout} {rTraits' : List ResolvedTraitRef}
    (htup : rty9.ty = .Tuple [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head none)
    (hct9 : resolveConstsAndTraitsLocal X86_64 pc.bundle κ.monoEnv [] [5, 7] 63 = .ok ([], rTraits'))
    (p1 p_target : MrPlace)
    (hal_tup : tupleFieldsAligned X86_64 p_target [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] = true)
    (ℓ : Loan) (i : Nat) {offi : Offset}
    (hi : i = 0 ∨ i = 1)
    (hsfi : ([(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] : List (Offset × _root_.MiniRust.Ty))[i]? = some (offi, I.resolvedTy.ty))
    (v0 v1 vi : LLBCVal)
    (hvi : ([v0, v1] : List LLBCVal)[i]? = some vi) :
    let subApps := mkAdtSubApps pc.bundle borrowsPairAdtDecl [0]
      ((List.range κ.tyArgs.length).map TyApp.base) κ.constArgs
      ((List.range κ.traitArgs.length).map (@TraitArg.clause TyApp))
    let subTrArgs := buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map TyApp.base)
      κ.constArgs ((List.range κ.traitArgs.length).map (@TraitArg.clause TyApp)) [5, 7] rTraits'
    (ℓ ↦addr p_target) ⊢@{IProp GF}
      HasHolePlace κ (TyApp.ofPoly κ 10) p1 (.borrowMut ℓ (.tuple [v0, v1])) [.borrowMut, .field i]
        (TyApp.poly 0 subApps [] subTrArgs) (placeOffset p_target offi) vi := by
  have hgp9 : getPolyTy? pc.bundle 9 = .ok (.Adt 1 [0] [] [5, 7]) := by rw [hbundle]; exact borrows_getPolyTy9 o
  have hgp10 : getPolyTy? pc.bundle 10 = .ok (.Ref .Mutable 9) := by rw [hbundle]; exact borrows_getPolyTy10 o
  have hres10_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ 10) false 64 = .ok rty10 :=
    (TyApp.resolve?_ofPoly pc κ 10 false 64).trans hres10
  have hrl0 := resolveList?_ofPoly_base κ (T := X86_64) (pc := pc) 64
  have htrs0 := resolveTraitArgs?_ofPoly_clause κ (T := X86_64) (pc := pc)
  have hstep_bm : (ℓ ↦addr p_target) ⊢@{IProp GF}
      HasHolePlace κ (TyApp.ofPoly κ 10) p1 (.borrowMut ℓ (.tuple [v0, v1])) [.borrowMut]
        (TyApp.ofPoly κ 9) p_target (.tuple [v0, v1]) := by
    dsimp only [TyApp.ofPoly] at hres10_app ⊢
    iintro #Haddr
    iapply (HasStepPlace.to_HasHolePlace κ)
    iapply (HasStepPlace.borrowMut κ (p := p1) (p_mid := p_target) (ℓ := ℓ) (v_in := .tuple [v0, v1])
      hres10_app hrl0 htrs0 hgp10) $$ Haddr
  have hfield : HasPureHolePlace κ (TyApp.ofPoly κ 9) p_target (.tuple [v0, v1]) [.field i]
      (TyApp.poly 0 (mkAdtSubApps pc.bundle borrowsPairAdtDecl [0]
        ((List.range κ.tyArgs.length).map TyApp.base) κ.constArgs
        ((List.range κ.traitArgs.length).map (@TraitArg.clause TyApp))) []
        (buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map TyApp.base)
          κ.constArgs ((List.range κ.traitArgs.length).map (@TraitArg.clause TyApp)) [5, 7] rTraits'))
      (placeOffset p_target offi) vi := by
    have hadt : findAdt? pc.bundle 1 = .ok borrowsPairAdtDecl := by rw [hbundle]; exact borrows_adt1_find o
    have hres9_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ 9) false 64 = .ok rty9 :=
      (TyApp.resolve?_ofPoly pc κ 9 false 64).trans hres9
    have hct' : resolveConstsAndTraitsLocal X86_64 pc.bundle
        { tyArgs := κ.tyArgs.map (·.resolvedTy), constArgs := κ.constArgs,
          traitArgs := κ.traitArgs.map (·.resolvedRef) } [] [5, 7] 63 = .ok ([], rTraits') := hct9
    have hti : (([0, 0] : List PolyTyId).map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle borrowsPairAdtDecl [0]
          ((List.range κ.tyArgs.length).map TyApp.base) κ.constArgs
          ((List.range κ.traitArgs.length).map (@TraitArg.clause TyApp))) []
        (buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map TyApp.base)
          κ.constArgs ((List.range κ.traitArgs.length).map (@TraitArg.clause TyApp)) [5, 7] rTraits')))[i]? =
        some (TyApp.poly 0 (mkAdtSubApps pc.bundle borrowsPairAdtDecl [0]
          ((List.range κ.tyArgs.length).map TyApp.base) κ.constArgs
          ((List.range κ.traitArgs.length).map (@TraitArg.clause TyApp))) []
          (buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map TyApp.base)
            κ.constArgs ((List.range κ.traitArgs.length).map (@TraitArg.clause TyApp)) [5, 7] rTraits')) := by
      rcases hi with rfl | rfl <;> rfl
    refine ⟨?_, by simp [ValHole.isPureProj]⟩
    exact .field hres9_app hrl0 htrs0 hgp9 hadt borrows_adt1_fields hct' hsem1
      borrows_adt1_notBox borrows_adt1_notUC htup rfl rfl hal_tup hti hsfi hvi (.nil _ _ _)
  iintro #Haddr
  rw [show ([.borrowMut, .field i] : ValHole) = [.borrowMut] ++ [.field i] from rfl]
  iapply (HasHolePlace_append κ (t₁ := TyApp.ofPoly κ 10) (t₂ := TyApp.ofPoly κ 9)
    (t₃ := TyApp.poly 0 (mkAdtSubApps pc.bundle borrowsPairAdtDecl [0]
      ((List.range κ.tyArgs.length).map TyApp.base) κ.constArgs
      ((List.range κ.traitArgs.length).map (@TraitArg.clause TyApp))) []
      (buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map TyApp.base)
        κ.constArgs ((List.range κ.traitArgs.length).map (@TraitArg.clause TyApp)) [5, 7] rTraits'))
    (p₁ := p1) (p₂ := p_target) (p₃ := placeOffset p_target offi)
    (v₁ := .borrowMut ℓ (.tuple [v0, v1])) (v₂ := .tuple [v0, v1]) (v₃ := vi)
    (h₁ := [.borrowMut]) (h₂ := [.field i]))
  · iapply hstep_bm $$ Haddr
  · iapply hfield.to_HasHolePlace

private theorem borrows_step_copy_borrowMutField_to_local {hlc : HasLC} {GF : BundledGFunctors}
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
    (hCopyI : IsCopyInterp I)
    {rty0 rty9 rty10 : ResolvedTy}
    (hres0 : ctx.κ.resolvePoly? 0 false = .ok rty0)
    (hres9 : ctx.κ.resolvePoly? 9 false = .ok rty9)
    (hres10 : ctx.κ.resolvePoly? 10 false = .ok rty10)
    {off0 off1 : Offset} {head : TupleHeadLayout} {rTraits' : List ResolvedTraitRef}
    (htup : rty9.ty = .Tuple [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head none)
    (_hwf9 : rty9.ty.Wf X86_64 pc.env.prog)
    {sz0 sz9 : Size} {al0 al9 : Align}
    (hlay0 : I.resolvedTy.ty.layout? X86_64 = some (.Sized sz0 al0))
    (hlay9 : rty9.ty.layout? X86_64 = some (.Sized sz9 al9))
    (hpt9 : rty9.pointee.layout = .Sized sz9 al9)
    (hsz9_inb : SpecInt.inBounds sz9.bytes .Signed (Target.ptrSize X86_64) = true)
    (hfr9 : rty9.pointee.freeze = true)
    (hct9 : resolveConstsAndTraitsLocal X86_64 pc.bundle ctx.κ.monoEnv [] [5, 7] 63 = .ok ([], rTraits'))
    (hfree : I.resolvedTy.pointee.freeze = true)
    (hnsp0 : I.resolvedTy.ty.hasNoSafePtrs = true)
    (dst : Nat) (i : Nat) {offi : Offset}
    (hi : i = 0 ∨ i = 1)
    (hsfi : ([(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] : List (Offset × _root_.MiniRust.Ty))[i]? = some (offi, I.resolvedTy.ty))
    (hoff_le : offi ≤ sz9)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {reg : MiniRust.LLBC.Region}
    {st : AstState X86_64 ctx ci (.Assign
      { kind := .Local dst, ty := .TypeVar { depth := 0, id := 0 } }
      (.Use (.Copy (llbcPairCopyFieldPlace 1 i reg)) true) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hst_fr : st.th.curFrame = .ret fr)
    (idDst : AllocId) (baDst : Address)
    (id1 : AllocId) (ba1 : Address)
    (ℓ : Loan) (p_target : MrPlace)
    (hal9_target : p_target.aligned = true ∧ p_target.ptr.metadata = none ∧
      al9.isAligned p_target.ptr.thin_pointer.addr = true)
    (hbaT_inb : SpecInt.inBounds (p_target.ptr.thin_pointer.addr + sz9.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (hbaT_pos : 0 < p_target.ptr.thin_pointer.addr)
    (hal_tup : tupleFieldsAligned X86_64 p_target [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] = true)
    {v0 v1 vi : LLBCVal}
    (hvi : ([v0, v1] : List LLBCVal)[i]? = some vi)
    (hv0_ok : v0 ≠ .bot ∧ v0.hasOuterLoan = false ∧ v0.hasNoBot = true ∧ v0.hasNoOuterUnsafeCell = true ∧
      (I.resolvedTy.pointee.freeze = true ∨ v0.hasNoOuterAdt = true))
    (hv1_ok : v1 ≠ .bot ∧ v1.hasOuterLoan = false ∧ v1.hasNoBot = true ∧ v1.hasNoOuterUnsafeCell = true ∧
      (I.resolvedTy.pointee.freeze = true ∨ v1.hasNoOuterAdt = true))
    (hvi_ok : vi ≠ .bot ∧ vi.hasOuterLoan = false ∧ vi.hasNoBot = true ∧ vi.hasNoOuterUnsafeCell = true ∧
      (I.resolvedTy.pointee.freeze = true ∨ vi.hasNoOuterAdt = true))
    (hpts_sz0 : I.resolvedTy.pointee.layout = .Sized sz0 al0) :
    localPlace X86_64 fr 1 id1 ba1 rty10.ty sz8 al8 -∗
    localPlace X86_64 fr dst idDst baDst I.resolvedTy.ty sz0 al0 -∗
    alloc_info (T := X86_64) idDst .Stack baDst sz0 al0 -∗
    (ℓ ↦addr p_target) -∗
    live_place_inbounds X86_64 p_target sz9 -∗
    locOwn (GF := GF) ci.γf (.alloc idDst) 0 .bot -∗
    locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1])) -∗
    ((locOwn (GF := GF) ci.γf (.alloc idDst) 0 vi -∗
      locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1])) -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F (.Assign
        { kind := .Local dst, ty := .TypeVar { depth := 0, id := 0 } }
        (.Use (.Copy (llbcPairCopyFieldPlace 1 i reg)) true) :: rest) post st) := by
  have hgp0 : getPolyTy? pc.bundle 0 = .ok (.TypeVar 0 0) := by rw [hbundle]; exact borrows_getPolyTy0 o
  have hres0_app : TyApp.resolve? X86_64 pc ctx.κ (TyApp.ofPoly ctx.κ 0) false 64 = .ok rty0 :=
    (TyApp.resolve?_ofPoly pc ctx.κ 0 false 64).trans hres0
  have hr0_eq := borrows_resolve_var0 ctx.κ hbundle hI0 hres0
  have hct9' : resolveConstsAndTraitsLocal X86_64 pc.bundle
      { tyArgs := ctx.κ.tyArgs.map (·.resolvedTy), constArgs := ctx.κ.constArgs,
        traitArgs := ctx.κ.traitArgs.map (·.resolvedRef) } [] [5, 7] 63 = .ok ([], rTraits') := hct9
  let tyApps := (List.range ctx.κ.tyArgs.length).map TyApp.base
  let trArgs := (List.range ctx.κ.traitArgs.length).map (@TraitArg.clause TyApp)
  let subApps := mkAdtSubApps pc.bundle borrowsPairAdtDecl [0] tyApps ctx.κ.constArgs trArgs
  let subTrArgs := buildTraitArgs pc.bundle tyApps ctx.κ.constArgs trArgs [5, 7] rTraits'
  let tF : TyApp := TyApp.poly 0 subApps [] subTrArgs
  have hpo_f : pc.bundle.hasPointeeOnly = false := by rw [hbundle]; rfl
  have hadt_bv : adtUsesTypeVarByValue pc.bundle borrowsPairAdtDecl 0 = true := by rw [hbundle]; rfl
  have hsub_eq : subApps = [TyApp.polyNoTrees 0 tyApps ctx.κ.constArgs trArgs] := by
    simp only [subApps, mkAdtSubApps, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      hpo_f, Bool.false_and, Bool.and_false]; rfl
  have hrl0 := resolveList?_ofPoly_base ctx.κ (T := X86_64) (pc := pc) 64
  have htrs0 := resolveTraitArgs?_ofPoly_clause ctx.κ (T := X86_64) (pc := pc)
  have hrl_nt : TyApp.resolveList? X86_64 pc ctx.κ tyApps true 64 = .ok (ctx.κ.tyArgs.map (·.resolvedTy)) := hrl0
  have htrs_nt : TyApp.resolveTraitArgs? X86_64 pc ctx.κ trArgs = .ok (ctx.κ.traitArgs.map (·.resolvedRef)) := htrs0
  have hpo_I : I.resolvedTy.isPointeeOnly = false := by
    have hmap' : ctx.κ.monoEnv.tyArgs[0]? = some I.resolvedTy := by dsimp only [InstCtx.monoEnv]; simp [hI0]
    have hres0' := hres0
    unfold InstCtx.resolvePoly? MiniRust.Poly.resolvePoly? at hres0'
    rw [hgp0] at hres0'; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hres0'
    rw [hmap'] at hres0'; dsimp only at hres0'
    cases hpo : I.resolvedTy.isPointeeOnly
    · rfl
    · simp [hpo, throw, throwThe, MonadExceptOf.throw] at hres0'
  have hnt_res : ∃ r_nt, TyApp.resolve? X86_64 pc ctx.κ (TyApp.polyNoTrees 0 tyApps ctx.κ.constArgs trArgs) true 64 = .ok r_nt ∧
      r_nt.ty = rty0.ty ∧ r_nt.pointee = rty0.pointee ∧ r_nt.isPointeeOnly = false := by
    have hmap : (ctx.κ.tyArgs.map (·.resolvedTy))[0]? = some I.resolvedTy := by simp [hI0]
    have hmap' : ctx.κ.monoEnv.tyArgs[0]? = some I.resolvedTy := by dsimp only [InstCtx.monoEnv]; simp [hI0]
    have hres0' := hres0
    unfold InstCtx.resolvePoly? MiniRust.Poly.resolvePoly? at hres0'
    rw [hgp0] at hres0'
    dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hres0'
    rw [hmap'] at hres0'; dsimp only at hres0'
    simp only [hpo_I, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hres0'
    injection hres0' with heq0; subst heq0
    unfold TyApp.resolve?
    rw [hrl_nt, htrs_nt]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp0]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]; rw [hmap]; dsimp only
    simp only [hpo_I, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨r_nt, hr_nt_res, hr_nt_ty, hr_nt_pt, hr_nt_po⟩ := hnt_res
  have hrl_sub : TyApp.resolveList? X86_64 pc ctx.κ subApps true 64 = .ok [r_nt] := by
    rw [hsub_eq]; simp only [TyApp.resolveList?, hr_nt_res]; rfl
  have htrs_sub : TyApp.resolveTraitArgs? X86_64 pc ctx.κ subTrArgs = .ok rTraits' := by
    have hct'' : resolveConstsAndTraits X86_64 pc.bundle
        { tyArgs := ctx.κ.tyArgs.map (·.resolvedTy), constArgs := ctx.κ.constArgs,
          traitArgs := ctx.κ.traitArgs.map (·.resolvedRef) } [] [5, 7] 63 = .ok ([], rTraits') := hct9'
    exact resolveTraitArgs?_buildTraitArgs ctx.κ htrs0 hct''
  have hresF_ex : ∃ rtyF, TyApp.resolve? X86_64 pc ctx.κ tF false 64 = .ok rtyF ∧
      rtyF.ty = I.resolvedTy.ty ∧ rtyF.pointee = I.resolvedTy.pointee := by
    dsimp only [tF]
    unfold TyApp.resolve?
    rw [hrl_sub, htrs_sub]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp0]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    simp only [List.getElem?_cons_zero, hr_nt_po, bne_self_eq_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, hr_nt_ty.trans hr0_eq.1, hr_nt_pt.trans hr0_eq.2⟩
  obtain ⟨rtyF, hresF, hrF_ty, hrF_pt⟩ := hresF_ex
  have hinner_res : ∃ rtyI,
      TyApp.resolve? X86_64 pc ctx.κ (TyApp.polyNoTrees 0 tyApps ctx.κ.constArgs trArgs) false 64 = .ok rtyI := by
    have hmap : (ctx.κ.tyArgs.map (·.resolvedTy))[0]? = some I.resolvedTy := by simp [hI0]
    unfold TyApp.resolve?
    rw [hrl_nt, htrs_nt]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp0]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]; rw [hmap]; dsimp only
    simp only [hpo_I, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨rtyI, hinner_res⟩ := hinner_res
  have hsub0 : subApps[0]? = some (TyApp.polyNoTrees 0 tyApps ctx.κ.constArgs trArgs) := by rw [hsub_eq]; rfl
  have hlen0 : 0 < ctx.κ.tyArgs.length := (List.getElem?_eq_some_iff.mp hI0).1
  have harg0 : tyApps[0]? = some (.base 0) := by simp [tyApps, hlen0]
  have hf_conc : ∀ af v mv, 0 < af → concretizesApp ctx.κ tF v mv af = I.concretizes v mv := by
    intro af v mv _
    dsimp only [tF] at hresF ⊢
    rw [concretizesApp_poly]; unfold concretizesPolyApp
    simp only [TyApp.polyWith_true, hresF, hrl_sub, htrs_sub, hgp0, beq_self_eq_true, ↓reduceIte]
    split
    · rename_i a ha; rw [hsub0] at ha; cases ha
      rw [concretizesApp_polyNoTrees]; unfold concretizesPolyApp
      simp only [TyApp.polyWith_false, hinner_res, hrl_nt, htrs_nt, hgp0, beq_self_eq_true, ↓reduceIte]
      split
      · rename_i a' ha'; rw [harg0] at ha'; cases ha'; rw [concretizesApp.eq_def]; simp [hI0]
      · rename_i hn'; rw [harg0] at hn'; cases hn'
    · rename_i hn; rw [hsub0] at hn; cases hn
  have hf_na : ∀ γt {v : LLBCVal},
      v ≠ .bot → (∀ ℓ, v ≠ .loanMut ℓ) → (∀ ℓ s, v ≠ .loanShr ℓ s) →
      (evalTyAppPreds ctx.κ tF).ownNoAddr γt v = I.ownNoAddr γt v := by
    intro γt v hne hnmut hnshr
    dsimp only [tF] at hresF ⊢
    rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, hresF, hrl_sub, htrs_sub, hgp0, beq_self_eq_true, ↓reduceIte]
    cases v with
    | bot => exact absurd rfl hne
    | loanMut ℓ => exact absurd rfl (hnmut ℓ)
    | loanShr ℓ s => exact absurd rfl (hnshr ℓ s)
    | _ =>
      split
      · rename_i a ha; rw [hsub0] at ha; cases ha
        rw [evalOwnNoAddr_polyNoTrees]; unfold evalOwnNoAddrPoly
        simp only [TyApp.polyWith_false, hinner_res, hrl_nt, htrs_nt, hgp0, beq_self_eq_true, ↓reduceIte]
        split
        · rename_i a' ha'; rw [harg0] at ha'; cases ha'; rw [evalOwnNoAddr.eq_def]; simp [hI0]
        · rename_i hn'; rw [harg0] at hn'; cases hn'
      · rename_i hn; rw [hsub0] at hn; cases hn
  have htrF : TyApp.TraitRefsWf X86_64 pc.env.prog tF := by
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
    have htr_sub : TyApp.TraitRefsWf.TraitRefsWfList X86_64 pc.env.prog subApps := by
      have hpo_f : pc.bundle.hasPointeeOnly = false := by rw [hbundle]; rfl
      have hadt_bv : adtUsesTypeVarByValue pc.bundle borrowsPairAdtDecl 0 = true := by
        rw [hbundle]; rfl
      simp only [subApps, mkAdtSubApps, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
        hpo_f, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, TyApp.polyWith,
        TyApp.TraitRefsWf.TraitRefsWfList]
      exact ⟨hwf_nt, trivial⟩
    have hrt_wf : ∀ tr ∈ rTraits', LLBC.Poly.ResolvedTraitRefWf X86_64 pc.env.prog tr :=
      resolveConstsAndTraitsLocal_traitsWf _ ctx.κ.monoEnvWf [] [5, 7] [] rTraits' hct9
    refine ⟨htr_sub, ?_⟩
    rw [TyApp.traitRefsWfTraitArgs_iff_all]
    exact buildTraitArgs_traitRefsWf hty_b htr_c hrt_wf
  have hcopyF : IsCopyApp ctx.κ tF := by
    intro γt v_cp
    cases v_cp with
    | bot =>
      dsimp only [tF]
      rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
      simp only [TyApp.polyWith_true]
      rw [hresF, hrl_sub, htrs_sub, hgp0]
      iintro %hf; exact False.elim hf
    | loanMut ℓ =>
      dsimp only [tF]
      rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
      simp only [TyApp.polyWith_true]
      rw [hresF, hrl_sub, htrs_sub, hgp0]
      iintro %hf; exact False.elim hf
    | loanShr ℓ s =>
      dsimp only [tF]
      rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
      simp only [TyApp.polyWith_true]
      rw [hresF, hrl_sub, htrs_sub, hgp0]
      iintro %hf; exact False.elim hf
    | _ =>
      rw [hf_na γt (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)]
      exact hCopyI γt _
  have hwfF : rtyF.ty.Wf X86_64 pc.env.prog := by rw [hrF_ty]; exact I.tyWf.1
  have hnspF : rtyF.ty.hasNoSafePtrs = true := by rw [hrF_ty]; exact hnsp0
  have hptF_sz : rtyF.pointee.layout.isSized = true := by rw [hrF_pt, hpts_sz0]; rfl
  have hptF_fr : rtyF.pointee.freeze = true ∨ vi.hasNoOuterAdt = true := Or.inl (by rw [hrF_pt]; exact hfree)
  have hwf0_rty : rty0.ty.Wf X86_64 pc.env.prog := by rw [hr0_eq.1]; exact I.tyWf.1
  have hpt0_sz : rty0.pointee.layout.isSized = true := by rw [hr0_eq.2, hpts_sz0]; rfl
  have hpt0_fr : rty0.pointee.freeze = true ∨ vi.hasNoOuterAdt = true := Or.inl (by rw [hr0_eq.2]; exact hfree)
  have htr0 : TyApp.TraitRefsWf X86_64 pc.env.prog (TyApp.ofPoly ctx.κ 0) := TyApp.traitRefsWf_ofPoly ctx.κ 0
  have hnc0 : TyAppNoCycleStubs (TyApp.ofPoly ctx.κ 0) := tyAppNoCycleStubs_ofPoly ctx.κ 0
  have hiff0 := evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf ctx.κ htr0 hnc0 hres0_app hpt0_sz
    ci.γt (stackPlace idDst baDst) vi hvi_ok.2.1 hvi_ok.2.2.1 hvi_ok.2.2.2.1 hpt0_fr
  iintro #Hlp1 #HlpDst #HinfoDst #Haddr #Hinb9 HownDst Hown1 Hcont
  have hloc_ext : ∀ (idx : Nat) (id : AllocId) (ba : Address) (ty : _root_.MiniRust.Ty) (sz : Size) (al : Align),
      localPlace (GF := GF) X86_64 fr idx id ba ty sz al ⊢@{IProp GF}
        ⌜fr.func.locals.get ⟨mkName idx⟩ = some ty ∧
          fr.locals.get ⟨mkName idx⟩ = some { addr := ba, provenance := some (id, ()) }⌝ ∗
        alloc_info (T := X86_64) id .Stack ba sz al := by
    intro idx id ba ty sz al; unfold localPlace; exact .rfl
  icases hloc_ext 1 id1 ba1 rty10.ty sz8 al8 $$ Hlp1 with ⟨_, #Hinfo1⟩
  icases hloc_ext dst idDst baDst I.resolvedTy.ty sz0 al0 $$ HlpDst with ⟨⟨%hftyDst, %hgetDst⟩, #HinfoDst_in⟩
  let Q_res : PolyPlaceExpr → IProp GF := fun _ =>
    iprop(locOwn (GF := GF) ci.γf (.alloc idDst) 0 vi ∗
      locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1])) ∗
      (locOwn (GF := GF) ci.γf (.alloc idDst) 0 vi -∗
        locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1])) -∗
        ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))
  have hnot_box : (∀ op, MiniRust.LLBC.Rvalue.Use (.Copy (llbcPairCopyFieldPlace 1 i reg)) true ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate (.TypeVar { depth := 0, id := 0 }) = false ∨
        ∀ ref ptrOp extraOps,
          MiniRust.LLBC.Rvalue.Use (.Copy (llbcPairCopyFieldPlace 1 i reg)) true ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)) := by
    refine ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩
  iapply (last_assign_simple' hnot_box Q_res)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi_inst⟩
  rw [hkrate, hptr, hbundle] at hpl hrl
  have hmD_eq : mD = .Local dst := borrows_placeLowers_local hpl
  subst hmD_eq; cases hpi
  obtain ⟨ptR, hmR_op, htyR_low⟩ := borrows_opLowers_copyFieldDerefLocal hi
    (by decide) (by decide) (by decide) (borrows_rvalueLowers_use hrl)
  have hptR_eq : ptR = 9 := borrows_tyLowers_pairCopy htyR_low
  subst hmR_op hptR_eq
  obtain ⟨mmP, rfl, hplP⟩ := borrows_valueInst_load hvi_inst
  obtain ⟨mTy, rfl, hresP⟩ := borrows_placeInst_fieldDerefLocal hplP
  have hmTy_eq : mTy = rty9.ty := by
    simp only [Bool.false_eq_true, ↓reduceIte] at hresP
    unfold resolvePolyTy? at hresP
    change ctx.κ.resolvePoly? 9 false = .ok rty9 at hres9
    unfold InstCtx.resolvePoly? at hres9
    rw [hres9] at hresP; cases hresP; rfl
  subst hmTy_eq
  let P_st : IProp GF := iprop(localPlace X86_64 fr dst idDst baDst I.resolvedTy.ty sz0 al0 ∗
    alloc_info (T := X86_64) idDst .Stack baDst sz0 al0 ∗
    locOwn (GF := GF) ci.γf (.alloc idDst) 0 .bot ∗
    LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
      (.Load (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) rty9.ty) (Int.ofNat i)))
      (fun mv ty' => iprop(⌜ty' = I.resolvedTy.ty⌝ ∗
        locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1])) ∗
        I.concretizes vi mv ∗
        I.ownNoAddr ci.γt vi)) ∗
    (locOwn (GF := GF) ci.γf (.alloc idDst) 0 vi -∗
      locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1])) -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))
  have hst_ent : P_st ⊢@{IProp GF}
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th (.Local ⟨mkName dst⟩)
        (fun p_dst ty_dst =>
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
            (.Load (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) rty9.ty) (Int.ofNat i)))
            (fun mv_src ty_src => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_dst rty_dst v_new,
              ⌜ty_dst = rty_dst.ty ∧ ty_dst = ty_src ∧ Target.WidePtrWf X86_64 ∧
                TyApp.TraitRefsWf X86_64 pc.env.prog t_dst ∧
                TyApp.resolve? X86_64 pc ctx.κ t_dst false 64 = .ok rty_dst ∧
                rty_dst.ty.Wf X86_64 pc.env.prog ∧
                v_new.hasOuterLoan = false ∧ v_new.hasNoBot = true ∧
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
                ⌜st.th = st.th⌝ ∗ Q_res (.Local dst))))) := by
    iintro ⟨#HlpD, #HinfoD, HownDst', Hval_wp', Hcont'⟩
    ihave HlpD_wp := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      (E := ⊤) (F := F) st.th fr dst idDst baDst I.resolvedTy.ty sz0 al0 hst_fr $$ HlpD
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HownDst' Hval_wp' Hcont'] HlpD_wp
    iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HownDst' Hcont'] Hval_wp'
    iintro %mv %tym ⟨%htym, Hown1', #Hconc_I, Hna_I⟩; subst htym
    iexists idDst, 0, .bot, baDst, sz0, al0, [], (TyApp.ofPoly ctx.κ 0), rty0, vi
    isplitr
    · ipureintro
      exact ⟨hr0_eq.1.symm, rfl, borrows_widePtrWf, htr0, hres0_app, hwf0_rty,
        hvi_ok.2.1, hvi_ok.2.2.1, hvi_ok.2.2.2.1, hpt0_sz, hpt0_fr⟩
    isplitr; · iexact HinfoD
    isplitr; · iapply HasHolePlace_nil
    isplitl [HownDst']; · iexact HownDst'
    isplitr; · (rw [show concretizesApp ctx.κ (TyApp.ofPoly ctx.κ 0) vi mv 64 = concretizesPoly ctx.κ 0 vi mv from rfl,
      borrows_var0_concretizes ctx.κ hbundle hI0 hres0 vi mv]; iexact Hconc_I)
    isplitl [Hna_I]; · (rw [borrows_var0_evalOwnNoAddr ctx.κ hbundle hI0 hres0 ci.γt hvi_ok.1 hvi_ok.2.1]; iexact Hna_I)
    iintro %v_dst' %hset_dst HownDst''
    have : v_dst' = vi := by cases hset_dst; rfl
    subst this
    isplitr; · ipureintro; rfl
    dsimp only [Q_res]; iframe HownDst'' Hown1' Hcont'
  have hval_wp : (localPlace X86_64 fr 1 id1 ba1 rty10.ty sz8 al8 ∗
      alloc_info (T := X86_64) id1 .Stack ba1 sz8 al8 ∗
      (ℓ ↦addr p_target) ∗
      live_place_inbounds X86_64 p_target sz9 ∗
      locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1]))) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.Load (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) rty9.ty) (Int.ofNat i)))
        (fun mv ty' => iprop(⌜ty' = I.resolvedTy.ty⌝ ∗
          locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1])) ∗
          I.concretizes vi mv ∗
          I.ownNoAddr ci.γt vi)) := by
    iintro ⟨#Hlp1', #Hinfo1', #Haddr', #Hinb9', Hown1'⟩
    iapply (lval_copy_noSafePtrs_hole hFuel hSemWf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost
      ci.tid st.th (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) rty9.ty) (Int.ofNat i)) _
      iprop(localPlace X86_64 fr 1 id1 ba1 rty10.ty sz8 al8 ∗
        alloc_info (T := X86_64) id1 .Stack ba1 sz8 al8 ∗
        (ℓ ↦addr p_target) ∗
        live_place_inbounds X86_64 p_target sz9 ∗
        locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1]))))
    · iintro ⟨#Hlp1'', #Hinfo1'', #Haddr'', #Hinb9'', Hown1''⟩
      ihave Hfld_wp := borrows_lplace_field_borrowMutPair hFuel hSemWf hbundle hsem1 hI0 hres0 hres9 hres10
        htup hlay0 hlay9 hpt9 hsz9_inb hfr9 st.th fr hst_fr id1 ba1 ℓ p_target hal9_target hbaT_inb hbaT_pos
        i hi hsfi hoff_le v0 v1 hv0_ok hv1_ok $$ Hlp1'' Hinfo1'' Haddr'' Hinb9'' Hown1''
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hfld_wp
      iintro %pr %tyr ⟨⟨%hpr, %htyr⟩, Hown1'''⟩; subst hpr htyr
      iexists id1, 10, (.borrowMut ℓ (.tuple [v0, v1])), ba1, sz8, al8, [.borrowMut, .field i],
        tF, rtyF, vi
      isplitr
      · ipureintro
        exact ⟨hrF_ty.symm, htrF, hresF, hwfF, hnspF, hcopyF,
          hvi_ok.2.1, hvi_ok.2.2.1, hvi_ok.2.2.2.1, hptF_sz, hptF_fr⟩
      isplitr; · iexact Hinfo1''
      isplitr; · iapply (borrows_hasHolePlace_borrowMutPair_field ctx.κ hbundle hsem1 hI0 hres0 hres9 hres10
        htup hct9 (stackPlace id1 ba1) p_target hal_tup ℓ i hi hsfi v0 v1 vi hvi) $$ Haddr''
      isplitl [Hown1''']; · iexact Hown1'''
      iintro %mv Hown1_back #Hc_cp Hna_cp
      isplitr; · ipureintro; exact hrF_ty
      isplitl [Hown1_back]; · iexact Hown1_back
      isplitr; · (rw [← hf_conc 64 vi mv (by decide)]; iexact Hc_cp)
      · have hne_loans : (∀ ℓ, vi ≠ .loanMut ℓ) ∧ (∀ ℓ s, vi ≠ .loanShr ℓ s) := by
          have hno := hvi_ok.2.1; cases vi <;> simp_all [LLBCVal.hasOuterLoan]
        rw [← hf_na ci.γt hvi_ok.1 hne_loans.1 hne_loans.2]; iexact Hna_cp
    · iframe Hlp1' Hinfo1' Haddr' Hinb9' Hown1'
  ihave Hval_res := hval_wp $$ [Hown1]
  · iframe Hlp1 Hinfo1 Haddr Hinb9 Hown1
  have hret_flag : (rvalueNeedsRetag (MiniRust.LLBC.Rvalue.Use (.Copy (llbcPairCopyFieldPlace 1 i reg)) true) &&
      !tyDefinitelyNoRetag ctx.krate (.TypeVar { depth := 0, id := 0 })) = true := by
    rw [hkrate]; rfl
  rw [hret_flag]
  simp only [↓reduceIte]
  ihave Hst_assign := lstmt_assign_loc_uninit_hole hFuel hSemWf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (F₁ := F) (F₂ := F) (F₃ := F) st.th (.Local ⟨mkName dst⟩)
    (.Load (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) rty9.ty) (Int.ofNat i)))
    (fun th1 => iprop(⌜th1 = st.th⌝ ∗ Q_res (.Local dst))) P_st hst_ent $$
    [HownDst Hval_res Hcont]
  · dsimp only [P_st]; iframe HlpDst HinfoDst_in HownDst Hval_res Hcont
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid (F₁ := F) (F₂ := F)) $$ [] Hst_assign
  iintro %th1 ⟨%hth1, HownDst', Hown1', Hcont'⟩; subst hth1
  isplitr; · ipureintro; rfl
  isplitl [HownDst' Hown1' Hcont']; · dsimp only [Q_res]; iframe HownDst' Hown1' Hcont'
  · isplit
    · iintro %mmDestV %thV %⟨hpiV, hsameV⟩ ⟨HownDst', Hown1', Hcont'⟩
      have hmmDV_eq : mmDestV = .Local ⟨mkName dst⟩ := by cases hpiV; rfl
      subst hmmDV_eq
      rcases hsameV with ⟨cV, f1V, f2V, uV, h1V, h2V, hfnV, hlocV, _⟩
      rw [h1V, Thread.curFrame_append_singleton] at hst_fr; cases hst_fr
      have hcurV : thV.curFrame = .ret f2V := by rw [h2V, Thread.curFrame_append_singleton]
      have hftyV : f2V.func.locals.get ⟨mkName dst⟩ = some I.resolvedTy.ty := by rw [hfnV]; exact hftyDst
      have hgetV : f2V.locals.get ⟨mkName dst⟩ = some { addr := baDst, provenance := some (idDst, ()) } := by
        rw [hlocV]; exact hgetDst
      have hstkV : ∃ init frame, thV.stack = init ++ [frame] := ⟨cV, f2V, congrArg Thread.stack h2V⟩
      unfold LStmtWP
      iintro Hframe Hpool
      iapply (wpi_fupd _).mpr
      iapply (iwp_evalStatement_validate_live (threadWP pc.env TermPost) NoErrPost ci.tid thV pc.env
        (.Local ⟨mkName dst⟩) false
        (fun th2 => iprop(|={⊤}=> LLBCFrame ctx.κ ci.γt ci.γf ∗ NaPool ci.γt F ∗ ⌜th2 = thV⌝ ∗
          (∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')))
        iprop(alloc_info (T := X86_64) idDst .Stack baDst sz0 al0 ∗
          LLBCFrame ctx.κ ci.γt ci.γf ∗ NaPool ci.γt F ∗
          locOwn (GF := GF) ci.γf (.alloc idDst) 0 vi ∗
          locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1])) ∗
          (locOwn (GF := GF) ci.γf (.alloc idDst) 0 vi -∗
            locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1])) -∗
            ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))
        ?_) $$ [Hframe Hpool HownDst' Hown1' Hcont']
      · iintro ⟨#HinfoDst_v, Hf, Hp, HoD', Ho1', Hc'⟩
        ihave HlpV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          (E := ⊤) (F := F) thV f2V dst idDst baDst I.resolvedTy.ty sz0 al0 hcurV $$ []
        · unfold localPlace; isplitr; · ipureintro; exact ⟨hftyV, hgetV⟩
          iexact HinfoDst_v
        ihave Hwplp := LPlaceWP_elim ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid $$ HlpV Hf Hp
        iapply (wpi_fupd _).mpr
        iapply wpi_wand $$ Hwplp [HoD' Ho1' Hc']
        iintro %res ⟨%hthV_eq, Hf', Hp', %hpV, %htyV⟩
        rcases res with ⟨⟨pV, tyV⟩, thV1⟩; dsimp only at hthV_eq hpV htyV; subst hthV_eq hpV htyV
        imod LLBCFrame.loc_acc ctx.κ ci.γt ci.γf (.alloc idDst) 0 vi $$ HoD' Hf' with ⟨Hcell, Href⟩
        icases locCells_stack_hole_acc ctx.κ ci.γt (baseAddr := baDst) $$ [] [] Hcell with ⟨HownPl, Hcell_back⟩
        · iexact HinfoDst_v
        · iapply HasHolePlace_nil
        irevert HownPl; rw [hiff0.to_eq]; iintro ⟨%mv_v, Hpts_v, Hc_v, Hna_v⟩
        irevert Hpts_v; rw [hr0_eq.1]; iintro Hpts_v
        icases live_place_pts_decode pc.env (stackPlace idDst baDst) (.own 1) mv_v I.resolvedTy.ty $$ Hpts_v with
          ⟨%bs_v, %hdec_v, Hraw_v, #Hvv_v⟩
        imodintro
        iexists mv_v, iprop(val_valid X86_64 pc.env mv_v I.resolvedTy.ty)
        isplitr
        · ipureintro; refine ⟨I.tyWf.1, borrows_widePtrWf, hstkV, ?_⟩
          iintro #Hvv'
          ihave Hchk := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost ci.tid (Ms := ⊤)
            pc.env mv_v I.resolvedTy.ty hnsp0 $$ Hvv'
          iapply wpi_wand $$ Hchk
          iintro %u _; cases u; iexact Hvv'
        isplitl [Hraw_v]
        · unfold live_place_pts; iexists bs_v; isplitr; · ipureintro; exact hdec_v
          iframe Hraw_v Hvv_v
        isplitr; · iexact Hvv_v
        iintro ⟨Hpts_v', _⟩
        ihave HownPl' := hiff0.mpr $$ [Hpts_v' Hc_v Hna_v]
        · iexists mv_v; isplitl [Hpts_v']; · rw [hr0_eq.1]; iexact Hpts_v'
          iframe Hc_v Hna_v
        ihave Hcell' := Hcell_back $$ %vi %vi [] HownPl'
        · ipureintro; rfl
        imod Href $$ %vi Hcell' with ⟨Hf'', HoD''⟩
        imodintro
        iframe Hf'' Hp'
        isplitr; · ipureintro; rfl
        iintro %st_fin %hsr_fin
        iapply Hc' $$ HoD'' Ho1'
        ipureintro; exact hsr_fin
      · iframe HinfoDst_in Hframe Hpool HownDst' Hown1' Hcont'
    · iintro %lid %lty %_ ⟨HownDst', Hown1', Hcont'⟩
      iapply Hcont' $$ HownDst' Hown1'

private theorem borrows_step_move_local_to_borrowMutField {hlc : HasLC} {GF : BundledGFunctors}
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
    {rty0 rty9 rty10 : ResolvedTy}
    (hres0 : ctx.κ.resolvePoly? 0 false = .ok rty0)
    (hres9 : ctx.κ.resolvePoly? 9 false = .ok rty9)
    (hres10 : ctx.κ.resolvePoly? 10 false = .ok rty10)
    {off0 off1 : Offset} {head : TupleHeadLayout} {rTraits' : List ResolvedTraitRef}
    (htup : rty9.ty = .Tuple [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head none)
    (_hwf9 : rty9.ty.Wf X86_64 pc.env.prog)
    {sz0 sz9 : Size} {al0 al9 : Align}
    (hlay0 : I.resolvedTy.ty.layout? X86_64 = some (.Sized sz0 al0))
    (hlay9 : rty9.ty.layout? X86_64 = some (.Sized sz9 al9))
    (hpt9 : rty9.pointee.layout = .Sized sz9 al9)
    (hsz9_inb : SpecInt.inBounds sz9.bytes .Signed (Target.ptrSize X86_64) = true)
    (hfr9 : rty9.pointee.freeze = true)
    (hct9 : resolveConstsAndTraitsLocal X86_64 pc.bundle ctx.κ.monoEnv [] [5, 7] 63 = .ok ([], rTraits'))
    (hfree : I.resolvedTy.pointee.freeze = true)
    (hnsp0 : I.resolvedTy.ty.hasNoSafePtrs = true)
    (src : Nat) (i : Nat) {offi : Offset}
    (hi : i = 0 ∨ i = 1)
    (hsfi : ([(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] : List (Offset × _root_.MiniRust.Ty))[i]? = some (offi, I.resolvedTy.ty))
    (hoff_le : offi ≤ sz9)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {reg : MiniRust.LLBC.Region}
    {st : AstState X86_64 ctx ci (.Assign (llbcPairCopyFieldPlace 1 i reg)
      (.Use (.Move { kind := .Local src, ty := .TypeVar { depth := 0, id := 0 } }) true) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hst_fr : st.th.curFrame = .ret fr)
    (idSrc : AllocId) (baSrc : Address)
    (id1 : AllocId) (ba1 : Address)
    (ℓ : Loan) (p_target : MrPlace)
    (hal9_target : p_target.aligned = true ∧ p_target.ptr.metadata = none ∧
      al9.isAligned p_target.ptr.thin_pointer.addr = true)
    (hbaT_inb : SpecInt.inBounds (p_target.ptr.thin_pointer.addr + sz9.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (hbaT_pos : 0 < p_target.ptr.thin_pointer.addr)
    (hal_tup : tupleFieldsAligned X86_64 p_target [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] = true)
    {v0 v1 vi v_src : LLBCVal}
    (hvi : ([v0, v1] : List LLBCVal)[i]? = some vi)
    (hv0_ok : v0 ≠ .bot ∧ v0.hasOuterLoan = false ∧ v0.hasNoBot = true ∧ v0.hasNoOuterUnsafeCell = true ∧
      (I.resolvedTy.pointee.freeze = true ∨ v0.hasNoOuterAdt = true))
    (hv1_ok : v1 ≠ .bot ∧ v1.hasOuterLoan = false ∧ v1.hasNoBot = true ∧ v1.hasNoOuterUnsafeCell = true ∧
      (I.resolvedTy.pointee.freeze = true ∨ v1.hasNoOuterAdt = true))
    (hvi_ok : vi ≠ .bot ∧ vi.hasOuterLoan = false ∧ vi.hasNoBot = true ∧ vi.hasNoOuterUnsafeCell = true ∧
      (I.resolvedTy.pointee.freeze = true ∨ vi.hasNoOuterAdt = true))
    (hvsrc_ok : v_src ≠ .bot ∧ v_src.hasOuterLoan = false ∧ v_src.hasNoBot = true ∧ v_src.hasNoOuterUnsafeCell = true ∧
      (I.resolvedTy.pointee.freeze = true ∨ v_src.hasNoOuterAdt = true))
    (hpts_sz0 : I.resolvedTy.pointee.layout = .Sized sz0 al0) :
    let v0' := if i = 0 then v_src else v0
    let v1' := if i = 0 then v1 else v_src
    localPlace X86_64 fr 1 id1 ba1 rty10.ty sz8 al8 -∗
    localPlace X86_64 fr src idSrc baSrc I.resolvedTy.ty sz0 al0 -∗
    alloc_info (T := X86_64) id1 .Stack ba1 sz8 al8 -∗
    (ℓ ↦addr p_target) -∗
    live_place_inbounds X86_64 p_target sz9 -∗
    locOwn (GF := GF) ci.γf (.alloc idSrc) 0 v_src -∗
    locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1])) -∗
    ((locOwn (GF := GF) ci.γf (.alloc idSrc) 0 .bot -∗
      locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0', v1'])) -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F (.Assign (llbcPairCopyFieldPlace 1 i reg)
        (.Use (.Move { kind := .Local src, ty := .TypeVar { depth := 0, id := 0 } }) true) :: rest) post st) := by
  intro v0' v1'
  have hgp0 : getPolyTy? pc.bundle 0 = .ok (.TypeVar 0 0) := by rw [hbundle]; exact borrows_getPolyTy0 o
  have hres0_app : TyApp.resolve? X86_64 pc ctx.κ (TyApp.ofPoly ctx.κ 0) false 64 = .ok rty0 :=
    (TyApp.resolve?_ofPoly pc ctx.κ 0 false 64).trans hres0
  have hr0_eq := borrows_resolve_var0 ctx.κ hbundle hI0 hres0
  have hct9' : resolveConstsAndTraitsLocal X86_64 pc.bundle
      { tyArgs := ctx.κ.tyArgs.map (·.resolvedTy), constArgs := ctx.κ.constArgs,
        traitArgs := ctx.κ.traitArgs.map (·.resolvedRef) } [] [5, 7] 63 = .ok ([], rTraits') := hct9
  let tyApps := (List.range ctx.κ.tyArgs.length).map TyApp.base
  let trArgs := (List.range ctx.κ.traitArgs.length).map (@TraitArg.clause TyApp)
  let subApps := mkAdtSubApps pc.bundle borrowsPairAdtDecl [0] tyApps ctx.κ.constArgs trArgs
  let subTrArgs := buildTraitArgs pc.bundle tyApps ctx.κ.constArgs trArgs [5, 7] rTraits'
  let tF : TyApp := TyApp.poly 0 subApps [] subTrArgs
  have hpo_f : pc.bundle.hasPointeeOnly = false := by rw [hbundle]; rfl
  have hadt_bv : adtUsesTypeVarByValue pc.bundle borrowsPairAdtDecl 0 = true := by rw [hbundle]; rfl
  have hsub_eq : subApps = [TyApp.polyNoTrees 0 tyApps ctx.κ.constArgs trArgs] := by
    simp only [subApps, mkAdtSubApps, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      hpo_f, Bool.false_and, Bool.and_false]; rfl
  have hrl0 := resolveList?_ofPoly_base ctx.κ (T := X86_64) (pc := pc) 64
  have htrs0 := resolveTraitArgs?_ofPoly_clause ctx.κ (T := X86_64) (pc := pc)
  have hrl_nt : TyApp.resolveList? X86_64 pc ctx.κ tyApps true 64 = .ok (ctx.κ.tyArgs.map (·.resolvedTy)) := hrl0
  have htrs_nt : TyApp.resolveTraitArgs? X86_64 pc ctx.κ trArgs = .ok (ctx.κ.traitArgs.map (·.resolvedRef)) := htrs0
  have hpo_I : I.resolvedTy.isPointeeOnly = false := by
    have hmap' : ctx.κ.monoEnv.tyArgs[0]? = some I.resolvedTy := by dsimp only [InstCtx.monoEnv]; simp [hI0]
    have hres0' := hres0
    unfold InstCtx.resolvePoly? MiniRust.Poly.resolvePoly? at hres0'
    rw [hgp0] at hres0'; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hres0'
    rw [hmap'] at hres0'; dsimp only at hres0'
    cases hpo : I.resolvedTy.isPointeeOnly
    · rfl
    · simp [hpo, throw, throwThe, MonadExceptOf.throw] at hres0'
  have hnt_res : ∃ r_nt, TyApp.resolve? X86_64 pc ctx.κ (TyApp.polyNoTrees 0 tyApps ctx.κ.constArgs trArgs) true 64 = .ok r_nt ∧
      r_nt.ty = rty0.ty ∧ r_nt.pointee = rty0.pointee ∧ r_nt.isPointeeOnly = false := by
    have hmap : (ctx.κ.tyArgs.map (·.resolvedTy))[0]? = some I.resolvedTy := by simp [hI0]
    have hmap' : ctx.κ.monoEnv.tyArgs[0]? = some I.resolvedTy := by dsimp only [InstCtx.monoEnv]; simp [hI0]
    have hres0' := hres0
    unfold InstCtx.resolvePoly? MiniRust.Poly.resolvePoly? at hres0'
    rw [hgp0] at hres0'
    dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hres0'
    rw [hmap'] at hres0'; dsimp only at hres0'
    simp only [hpo_I, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hres0'
    injection hres0' with heq0; subst heq0
    unfold TyApp.resolve?
    rw [hrl_nt, htrs_nt]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp0]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]; rw [hmap]; dsimp only
    simp only [hpo_I, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨r_nt, hr_nt_res, hr_nt_ty, hr_nt_pt, hr_nt_po⟩ := hnt_res
  have hrl_sub : TyApp.resolveList? X86_64 pc ctx.κ subApps true 64 = .ok [r_nt] := by
    rw [hsub_eq]; simp only [TyApp.resolveList?, hr_nt_res]; rfl
  have htrs_sub : TyApp.resolveTraitArgs? X86_64 pc ctx.κ subTrArgs = .ok rTraits' := by
    have hct'' : resolveConstsAndTraits X86_64 pc.bundle
        { tyArgs := ctx.κ.tyArgs.map (·.resolvedTy), constArgs := ctx.κ.constArgs,
          traitArgs := ctx.κ.traitArgs.map (·.resolvedRef) } [] [5, 7] 63 = .ok ([], rTraits') := hct9'
    exact resolveTraitArgs?_buildTraitArgs ctx.κ htrs0 hct''
  have hresF_ex : ∃ rtyF, TyApp.resolve? X86_64 pc ctx.κ tF false 64 = .ok rtyF ∧
      rtyF.ty = I.resolvedTy.ty ∧ rtyF.pointee = I.resolvedTy.pointee := by
    dsimp only [tF]
    unfold TyApp.resolve?
    rw [hrl_sub, htrs_sub]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp0]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    simp only [List.getElem?_cons_zero, hr_nt_po, bne_self_eq_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, hr_nt_ty.trans hr0_eq.1, hr_nt_pt.trans hr0_eq.2⟩
  obtain ⟨rtyF, hresF, hrF_ty, hrF_pt⟩ := hresF_ex
  have hinner_res : ∃ rtyI,
      TyApp.resolve? X86_64 pc ctx.κ (TyApp.polyNoTrees 0 tyApps ctx.κ.constArgs trArgs) false 64 = .ok rtyI := by
    have hmap : (ctx.κ.tyArgs.map (·.resolvedTy))[0]? = some I.resolvedTy := by simp [hI0]
    unfold TyApp.resolve?
    rw [hrl_nt, htrs_nt]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp0]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]; rw [hmap]; dsimp only
    simp only [hpo_I, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨rtyI, hinner_res⟩ := hinner_res
  have hsub0 : subApps[0]? = some (TyApp.polyNoTrees 0 tyApps ctx.κ.constArgs trArgs) := by rw [hsub_eq]; rfl
  have hlen0 : 0 < ctx.κ.tyArgs.length := (List.getElem?_eq_some_iff.mp hI0).1
  have harg0 : tyApps[0]? = some (.base 0) := by simp [tyApps, hlen0]
  have hf_conc : ∀ af v mv, 0 < af → concretizesApp ctx.κ tF v mv af = I.concretizes v mv := by
    intro af v mv _
    dsimp only [tF] at hresF ⊢
    rw [concretizesApp_poly]; unfold concretizesPolyApp
    simp only [TyApp.polyWith_true, hresF, hrl_sub, htrs_sub, hgp0, beq_self_eq_true, ↓reduceIte]
    split
    · rename_i a ha; rw [hsub0] at ha; cases ha
      rw [concretizesApp_polyNoTrees]; unfold concretizesPolyApp
      simp only [TyApp.polyWith_false, hinner_res, hrl_nt, htrs_nt, hgp0, beq_self_eq_true, ↓reduceIte]
      split
      · rename_i a' ha'; rw [harg0] at ha'; cases ha'; rw [concretizesApp.eq_def]; simp [hI0]
      · rename_i hn'; rw [harg0] at hn'; cases hn'
    · rename_i hn; rw [hsub0] at hn; cases hn
  have hf_na : ∀ γt {v : LLBCVal},
      v ≠ .bot → (∀ ℓ, v ≠ .loanMut ℓ) → (∀ ℓ s, v ≠ .loanShr ℓ s) →
      (evalTyAppPreds ctx.κ tF).ownNoAddr γt v = I.ownNoAddr γt v := by
    intro γt v hne hnmut hnshr
    dsimp only [tF] at hresF ⊢
    rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, hresF, hrl_sub, htrs_sub, hgp0, beq_self_eq_true, ↓reduceIte]
    cases v with
    | bot => exact absurd rfl hne
    | loanMut ℓ => exact absurd rfl (hnmut ℓ)
    | loanShr ℓ s => exact absurd rfl (hnshr ℓ s)
    | _ =>
      split
      · rename_i a ha; rw [hsub0] at ha; cases ha
        rw [evalOwnNoAddr_polyNoTrees]; unfold evalOwnNoAddrPoly
        simp only [TyApp.polyWith_false, hinner_res, hrl_nt, htrs_nt, hgp0, beq_self_eq_true, ↓reduceIte]
        split
        · rename_i a' ha'; rw [harg0] at ha'; cases ha'; rw [evalOwnNoAddr.eq_def]; simp [hI0]
        · rename_i hn'; rw [harg0] at hn'; cases hn'
      · rename_i hn; rw [hsub0] at hn; cases hn
  have htrF : TyApp.TraitRefsWf X86_64 pc.env.prog tF := by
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
    have htr_sub : TyApp.TraitRefsWf.TraitRefsWfList X86_64 pc.env.prog subApps := by
      simp only [subApps, mkAdtSubApps, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
        hpo_f, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, TyApp.polyWith,
        TyApp.TraitRefsWf.TraitRefsWfList]
      exact ⟨hwf_nt, trivial⟩
    have hrt_wf : ∀ tr ∈ rTraits', LLBC.Poly.ResolvedTraitRefWf X86_64 pc.env.prog tr :=
      resolveConstsAndTraitsLocal_traitsWf _ ctx.κ.monoEnvWf [] [5, 7] [] rTraits' hct9
    refine ⟨htr_sub, ?_⟩
    rw [TyApp.traitRefsWfTraitArgs_iff_all]
    exact buildTraitArgs_traitRefsWf hty_b htr_c hrt_wf
  have hwfF : rtyF.ty.Wf X86_64 pc.env.prog := by rw [hrF_ty]; exact I.tyWf.1
  have hptF_sz : rtyF.pointee.layout.isSized = true := by rw [hrF_pt, hpts_sz0]; rfl
  have hptF_fr : rtyF.pointee.freeze = true := by rw [hrF_pt]; exact hfree
  have hwf0_rty : rty0.ty.Wf X86_64 pc.env.prog := by rw [hr0_eq.1]; exact I.tyWf.1
  have hpt0_sz : rty0.pointee.layout.isSized = true := by rw [hr0_eq.2, hpts_sz0]; rfl
  have hv_fld' : ([v0', v1'] : List LLBCVal)[i]? = some v_src := by
    rcases hi with rfl | rfl <;> simp [v0', v1']
  have hv0'_ok : v0' ≠ .bot ∧ v0'.hasOuterLoan = false ∧ v0'.hasNoBot = true ∧
      v0'.hasNoOuterUnsafeCell = true ∧ (I.resolvedTy.pointee.freeze = true ∨ v0'.hasNoOuterAdt = true) := by
    rcases hi with rfl | rfl <;> simp [v0', hv0_ok, hvsrc_ok]
  have hv1'_ok : v1' ≠ .bot ∧ v1'.hasOuterLoan = false ∧ v1'.hasNoBot = true ∧
      v1'.hasNoOuterUnsafeCell = true ∧ (I.resolvedTy.pointee.freeze = true ∨ v1'.hasNoOuterAdt = true) := by
    rcases hi with rfl | rfl <;> simp [v1', hv1_ok, hvsrc_ok]
  iintro #Hlp1 #HlpSrc #Hinfo1 #Haddr #Hinb9 HownSrc Hown1 Hcont
  have hloc_ext : ∀ (idx : Nat) (id : AllocId) (ba : Address) (ty : _root_.MiniRust.Ty) (sz : Size) (al : Align),
      localPlace (GF := GF) X86_64 fr idx id ba ty sz al ⊢@{IProp GF}
        ⌜fr.func.locals.get ⟨mkName idx⟩ = some ty ∧
          fr.locals.get ⟨mkName idx⟩ = some { addr := ba, provenance := some (id, ()) }⌝ ∗
        alloc_info (T := X86_64) id .Stack ba sz al := by
    intro idx id ba ty sz al; unfold localPlace; exact .rfl
  icases hloc_ext src idSrc baSrc I.resolvedTy.ty sz0 al0 $$ HlpSrc with ⟨_, #HinfoSrc⟩
  let Q_res : PolyPlaceExpr → IProp GF := fun _ =>
    iprop(locOwn (GF := GF) ci.γf (.alloc idSrc) 0 .bot ∗
      locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0', v1'])) ∗
      (locOwn (GF := GF) ci.γf (.alloc idSrc) 0 .bot -∗
        locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0', v1'])) -∗
        ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))
  have hnot_box : (∀ op, MiniRust.LLBC.Rvalue.Use (.Move { kind := .Local src, ty := .TypeVar { depth := 0, id := 0 } }) true ≠
        .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate (llbcPairCopyFieldPlace 1 i reg).ty = false ∨
        ∀ ref ptrOp extraOps,
          MiniRust.LLBC.Rvalue.Use (.Move { kind := .Local src, ty := .TypeVar { depth := 0, id := 0 } }) true ≠
            .Aggregate (.Adt ref none none) (ptrOp :: extraOps)) := by
    refine ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩
  iapply (last_assign_simple' hnot_box Q_res)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi_inst⟩
  rw [hkrate, hptr, hbundle] at hpl hrl
  obtain ⟨ptD, hmD_eq, htyD_low⟩ := borrows_placeLowers_fieldDerefLocal hi (by decide) (by decide) (by decide) hpl
  have hptD_eq : ptD = 9 := borrows_tyLowers_pairCopy htyD_low
  subst hmD_eq hptD_eq
  obtain ⟨mTyD, rfl, hresPD⟩ := borrows_placeInst_fieldDerefLocal hpi
  have hmTyD_eq : mTyD = rty9.ty := by
    simp only [Bool.false_eq_true, ↓reduceIte] at hresPD
    unfold resolvePolyTy? at hresPD
    change ctx.κ.resolvePoly? 9 false = .ok rty9 at hres9
    unfold InstCtx.resolvePoly? at hres9
    rw [hres9] at hresPD; cases hresPD; rfl
  subst hmTyD_eq
  have hmR_eq : mR = .Load (.Local src) := by
    have huse := borrows_rvalueLowers_use hrl
    exact borrows_opLowers_moveLocal huse
  subst hmR_eq
  have hmmR_eq : mmR = .Load (.Local ⟨mkName src⟩) := borrows_valueInst_loadLocal hvi_inst
  subst hmmR_eq
  let P_st : IProp GF := iprop(localPlace X86_64 fr 1 id1 ba1 rty10.ty sz8 al8 ∗
    localPlace X86_64 fr src idSrc baSrc I.resolvedTy.ty sz0 al0 ∗
    alloc_info (T := X86_64) id1 .Stack ba1 sz8 al8 ∗
    alloc_info (T := X86_64) idSrc .Stack baSrc sz0 al0 ∗
    (ℓ ↦addr p_target) ∗
    live_place_inbounds X86_64 p_target sz9 ∗
    locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0, v1])) ∗
    locOwn (GF := GF) ci.γf (.alloc idSrc) 0 v_src ∗
    (locOwn (GF := GF) ci.γf (.alloc idSrc) 0 .bot -∗
      locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0', v1'])) -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))
  have hval_wp : localPlace X86_64 fr src idSrc baSrc I.resolvedTy.ty sz0 al0 ∗
      alloc_info (T := X86_64) idSrc .Stack baSrc sz0 al0 ∗
      locOwn (GF := GF) ci.γf (.alloc idSrc) 0 v_src ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.Load (.Local ⟨mkName src⟩))
        (fun mv ty' => iprop(⌜ty' = I.resolvedTy.ty⌝ ∗
          locOwn (GF := GF) ci.γf (.alloc idSrc) 0 .bot ∗
          I.concretizes v_src mv ∗
          I.ownNoAddr ci.γt v_src)) := by
    iintro ⟨#HlpS, #HinfoS, HownS⟩
    iapply (lval_move_noSafePtrs_root hFuel hSemWf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost
      ci.tid st.th (.Local ⟨mkName src⟩) _
      iprop(localPlace X86_64 fr src idSrc baSrc I.resolvedTy.ty sz0 al0 ∗
        alloc_info (T := X86_64) idSrc .Stack baSrc sz0 al0 ∗
        locOwn (GF := GF) ci.γf (.alloc idSrc) 0 v_src)) $$ [HownS]
    · iintro ⟨#HlpS', #HinfoS', HownS'⟩
      ihave HlpS_wp := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        (E := ⊤) (F := F) st.th fr src idSrc baSrc I.resolvedTy.ty sz0 al0 hst_fr $$ HlpS'
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [HownS'] HlpS_wp
      iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
      iexists idSrc, 0, v_src, baSrc, sz0, al0, rty0
      isplitr
      · ipureintro
        exact ⟨rfl, hr0_eq.1.symm, hres0, hwf0_rty, by rw [hr0_eq.1]; exact hnsp0,
          hvsrc_ok.2.1, hvsrc_ok.2.2.1, hvsrc_ok.2.2.2.1, hpt0_sz, Or.inl (by rw [hr0_eq.2]; exact hfree)⟩
      isplitr; · iexact HinfoS'
      isplitl [HownS']; · iexact HownS'
      iintro %mv HownS_bot #HcS HnaS
      irevert HnaS; dsimp only [ownValNoAddr]
      rw [borrows_var0_evalOwnNoAddr ctx.κ hbundle hI0 hres0 ci.γt hvsrc_ok.1 hvsrc_ok.2.1]
      iintro HnaS
      rw [hr0_eq.1, borrows_var0_concretizes ctx.κ hbundle hI0 hres0 v_src mv]
      isplitr; · ipureintro; rfl
      iframe HownS_bot HcS HnaS
    · iframe HlpS HinfoS HownS
  have hst_ent : P_st ⊢@{IProp GF}
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) rty9.ty) (Int.ofNat i))
        (fun p_dst ty_dst =>
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
            (.Load (.Local ⟨mkName src⟩))
            (fun mv_src ty_src => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_dst rty_dst v_old v_new,
              ⌜ty_dst = rty_dst.ty ∧ ty_dst = ty_src ∧ Target.WidePtrWf X86_64 ∧
                TyApp.TraitRefsWf X86_64 pc.env.prog t_dst ∧
                TyApp.resolve? X86_64 pc ctx.κ t_dst false 64 = .ok rty_dst ∧
                rty_dst.ty.Wf X86_64 pc.env.prog ∧
                (v_old = .bot ∨
                  (v_old.hasOuterLoan = false ∧ v_old.hasNoBot = true ∧ v_old.hasNoOuterUnsafeCell = true ∧
                    (rty_dst.pointee.freeze = true ∨ v_old.hasNoOuterAdt = true))) ∧
                v_new.hasOuterLoan = false ∧ v_new.hasNoBot = true ∧
                v_new.hasNoOuterUnsafeCell = true ∧
                rty_dst.pointee.layout.isSized = true ∧
                (rty_dst.pointee.freeze = true ∨ v_new.hasNoOuterAdt = true)⌝ ∗
              alloc_info (T := X86_64) id .Stack ba sz₀ al₀ ∗
              HasHolePlace ctx.κ (TyApp.ofPoly ctx.κ pty) (stackPlace id ba) v_loc hole t_dst p_dst v_old ∗
              locOwn (GF := GF) ci.γf (.alloc id) pty v_loc ∗
              concretizesApp ctx.κ t_dst v_new mv_src 64 ∗
              (evalTyAppPreds ctx.κ t_dst).ownNoAddr ci.γt v_new ∗
              (∀ v_loc' : LLBCVal,
                ⌜setHole v_loc hole v_new = some v_loc'⌝ -∗
                locOwn (GF := GF) ci.γf (.alloc id) pty v_loc' -∗
                ⌜st.th = st.th⌝ ∗ Q_res (.Field (.Deref (.Load (.Local 1)) 9) i))))) := by
    iintro ⟨#Hlp1', #HlpS', #Hinfo1', #HinfoS', #Haddr', #Hinb9', Hown1', HownS', Hcont'⟩
    ihave Hfld_wp := borrows_lplace_field_borrowMutPair hFuel hSemWf hbundle hsem1 hI0 hres0 hres9 hres10
      htup hlay0 hlay9 hpt9 hsz9_inb hfr9 st.th fr hst_fr id1 ba1 ℓ p_target hal9_target hbaT_inb hbaT_pos
      i hi hsfi hoff_le v0 v1 hv0_ok hv1_ok $$ Hlp1' Hinfo1' Haddr' Hinb9' Hown1'
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HownS' Hcont'] Hfld_wp
    iintro %pd %tyd ⟨⟨%hpd, %htyd⟩, Hown1''⟩; subst hpd htyd
    ihave Hval_res := hval_wp $$ [HownS']
    · iframe HlpS' HinfoS' HownS'
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hown1'' Hcont'] Hval_res
    iintro %mv %tym ⟨%htym, HownS_bot, #Hconc_I, Hna_I⟩; subst htym
    iexists id1, 10, (.borrowMut ℓ (.tuple [v0, v1])), ba1, sz8, al8, [.borrowMut, .field i],
      tF, rtyF, vi, v_src
    isplitr
    · ipureintro
      exact ⟨hrF_ty.symm, rfl, borrows_widePtrWf, htrF, hresF, hwfF,
        Or.inr ⟨hvi_ok.2.1, hvi_ok.2.2.1, hvi_ok.2.2.2.1, Or.inl hptF_fr⟩,
        hvsrc_ok.2.1, hvsrc_ok.2.2.1, hvsrc_ok.2.2.2.1, hptF_sz, Or.inl hptF_fr⟩
    isplitr; · iexact Hinfo1'
    isplitr
    · iapply (borrows_hasHolePlace_borrowMutPair_field ctx.κ hbundle hsem1 hI0 hres0 hres9 hres10
        htup hct9 (stackPlace id1 ba1) p_target hal_tup ℓ i hi hsfi v0 v1 vi hvi) $$ Haddr'
    isplitl [Hown1'']; · iexact Hown1''
    isplitr; · (rw [hf_conc 64 v_src mv (by decide)]; iexact Hconc_I)
    isplitl [Hna_I]
    · have hne_loans : (∀ ℓ, v_src ≠ .loanMut ℓ) ∧ (∀ ℓ s, v_src ≠ .loanShr ℓ s) := by
        have hno := hvsrc_ok.2.1; cases v_src <;> simp_all [LLBCVal.hasOuterLoan]
      rw [hf_na ci.γt hvsrc_ok.1 hne_loans.1 hne_loans.2]; iexact Hna_I
    iintro %v_loc' %hset_loc Hown1_new
    have hvloc_eq : v_loc' = .borrowMut ℓ (.tuple [v0', v1']) := by
      rcases hi with rfl | rfl <;> (simp only [setHole] at hset_loc; cases hset_loc; rfl)
    subst hvloc_eq
    isplitr; · ipureintro; rfl
    dsimp only [Q_res]; iframe HownS_bot Hown1_new Hcont'
  have hret_flag : (rvalueNeedsRetag (MiniRust.LLBC.Rvalue.Use
        (.Move { kind := .Local src, ty := .TypeVar { depth := 0, id := 0 } }) true) &&
      !tyDefinitelyNoRetag ctx.krate (llbcPairCopyFieldPlace 1 i reg).ty) = true := by
    rw [hkrate]; rfl
  rw [hret_flag]; simp only [↓reduceIte]
  ihave Hst_assign := lstmt_assign_loc_hole hFuel hSemWf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (F₁ := F) (F₂ := F) (F₃ := F) st.th
    (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) rty9.ty) (Int.ofNat i))
    (.Load (.Local ⟨mkName src⟩))
    (fun th1 => iprop(⌜th1 = st.th⌝ ∗ Q_res (.Field (.Deref (.Load (.Local 1)) 9) i))) P_st hst_ent $$
    [Hown1 HownSrc Hcont]
  · dsimp only [P_st]; iframe Hlp1 HlpSrc Hinfo1 HinfoSrc Haddr Hinb9 Hown1 HownSrc Hcont
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid (F₁ := F) (F₂ := F)) $$ [] Hst_assign
  iintro %th1 ⟨%hth1, HownS_bot, Hown1', Hcont'⟩; subst hth1
  isplitr; · ipureintro; rfl
  isplitl [HownS_bot Hown1' Hcont']; · dsimp only [Q_res]; iframe HownS_bot Hown1' Hcont'
  · isplit
    · iintro %mmDestV %thV %⟨hpiV, hsameV⟩ ⟨HownS_bot, Hown1', Hcont'⟩
      obtain ⟨mTyV, hmmDV_eq, hresPV⟩ := borrows_placeInst_fieldDerefLocal hpiV
      have hmTyV_eq : mTyV = rty9.ty := by
        simp only [Bool.false_eq_true, ↓reduceIte] at hresPV
        unfold resolvePolyTy? at hresPV
        change ctx.κ.resolvePoly? 9 false = .ok rty9 at hres9
        unfold InstCtx.resolvePoly? at hres9
        rw [hres9] at hresPV; cases hresPV; rfl
      subst hmmDV_eq hmTyV_eq
      rcases hsameV with ⟨cV, f1V, f2V, uV, h1V, h2V, hfnV, hlocV, _⟩
      rw [h1V, Thread.curFrame_append_singleton] at hst_fr; cases hst_fr
      have hcurV : thV.curFrame = .ret f2V := by rw [h2V, Thread.curFrame_append_singleton]
      have hloc_ext1 : localPlace (GF := GF) X86_64 fr 1 id1 ba1 rty10.ty sz8 al8 ⊢@{IProp GF}
          ⌜fr.func.locals.get ⟨mkName 1⟩ = some rty10.ty ∧
            fr.locals.get ⟨mkName 1⟩ = some { addr := ba1, provenance := some (id1, ()) }⌝ := by
        unfold localPlace; iintro ⟨%h1, _⟩; ipureintro; exact h1
      icases hloc_ext1 $$ Hlp1 with ⟨%hfty1, %hget1⟩
      have hlp1V_ent : alloc_info (T := X86_64) id1 .Stack ba1 sz8 al8 ⊢@{IProp GF}
          localPlace X86_64 f2V 1 id1 ba1 rty10.ty sz8 al8 := by
        unfold localPlace; iintro H; isplitr
        · ipureintro; exact ⟨by rw [hfnV]; exact hfty1, by rw [hlocV]; exact hget1⟩
        · iexact H
      ihave #Hlp1V := hlp1V_ent $$ Hinfo1
      have hstkV : ∃ init frame, thV.stack = init ++ [frame] := ⟨cV, f2V, congrArg Thread.stack h2V⟩
      unfold LStmtWP
      iintro Hframe Hpool
      iapply (wpi_fupd _).mpr
      iapply (iwp_evalStatement_validate_live (threadWP pc.env TermPost) NoErrPost ci.tid thV pc.env
        (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) rty9.ty) (Int.ofNat i)) false
        (fun th2 => iprop(|={⊤}=> LLBCFrame ctx.κ ci.γt ci.γf ∗ NaPool ci.γt F ∗ ⌜th2 = thV⌝ ∗
          (∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')))
        iprop(localPlace X86_64 f2V 1 id1 ba1 rty10.ty sz8 al8 ∗
          alloc_info (T := X86_64) id1 .Stack ba1 sz8 al8 ∗
          (ℓ ↦addr p_target) ∗ live_place_inbounds X86_64 p_target sz9 ∗
          LLBCFrame ctx.κ ci.γt ci.γf ∗ NaPool ci.γt F ∗
          locOwn (GF := GF) ci.γf (.alloc idSrc) 0 .bot ∗
          locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0', v1'])) ∗
          (locOwn (GF := GF) ci.γf (.alloc idSrc) 0 .bot -∗
            locOwn (GF := GF) ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0', v1'])) -∗
            ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))
        ?_) $$ [Hframe Hpool HownS_bot Hown1' Hcont']
      · iintro ⟨#Hlp1V', #Hinfo1', #Haddr', #Hinb9', Hf, Hp, HoS', Ho1', Hc'⟩
        ihave HplV := borrows_lplace_field_borrowMutPair hFuel hSemWf hbundle hsem1 hI0 hres0 hres9 hres10
          htup hlay0 hlay9 hpt9 hsz9_inb hfr9 thV f2V hcurV id1 ba1 ℓ p_target hal9_target hbaT_inb hbaT_pos
          i hi hsfi hoff_le v0' v1' hv0'_ok hv1'_ok $$ Hlp1V' Hinfo1' Haddr' Hinb9' Ho1'
        ihave Hwplp := LPlaceWP_elim ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid $$ HplV Hf Hp
        iapply (wpi_fupd _).mpr
        iapply wpi_wand $$ Hwplp [HoS' Hc']
        iintro %res ⟨%hthV_eq, Hf', Hp', ⟨%hpV, %htyV⟩, Ho1''⟩
        rcases res with ⟨⟨pV, tyV⟩, thV1⟩; dsimp only at hthV_eq hpV htyV; subst hthV_eq hpV htyV
        imod LLBCFrame.loc_acc ctx.κ ci.γt ci.γf (.alloc id1) 10 (.borrowMut ℓ (.tuple [v0', v1'])) $$
          Ho1'' Hf' with ⟨Hcell, Href⟩
        ihave #Hhole_fld := borrows_hasHolePlace_borrowMutPair_field ctx.κ hbundle hsem1 hI0 hres0 hres9 hres10
          htup hct9 (stackPlace id1 ba1) p_target hal_tup ℓ i hi hsfi v0' v1' v_src hv_fld' $$ Haddr'
        icases HasHolePlace_noCycleStubs ctx.κ (TyApp.ofPoly ctx.κ 10) (stackPlace id1 ba1)
          (.borrowMut ℓ (.tuple [v0', v1'])) [.borrowMut, .field i] tF (placeOffset p_target offi) v_src
          (tyAppNoCycleStubs_ofPoly ctx.κ 10) $$ Hhole_fld with %hncF
        have hiffF := evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf ctx.κ htrF hncF hresF hptF_sz
          ci.γt (placeOffset p_target offi) v_src hvsrc_ok.2.1 hvsrc_ok.2.2.1 hvsrc_ok.2.2.2.1 (Or.inl hptF_fr)
        icases locCells_stack_hole_acc ctx.κ ci.γt (baseAddr := ba1) $$ [] [] Hcell with ⟨HownPl, Hcell_back⟩
        · iexact Hinfo1'
        · iexact Hhole_fld
        irevert HownPl; rw [hiffF.to_eq]; iintro ⟨%mv_v, Hpts_v, Hc_v, Hna_v⟩
        irevert Hpts_v; rw [hrF_ty]; iintro Hpts_v
        icases live_place_pts_decode pc.env (placeOffset p_target offi) (.own 1) mv_v I.resolvedTy.ty $$ Hpts_v with
          ⟨%bs_v, %hdec_v, Hraw_v, #Hvv_v⟩
        imodintro
        iexists mv_v, iprop(val_valid X86_64 pc.env mv_v I.resolvedTy.ty)
        isplitr
        · ipureintro; refine ⟨I.tyWf.1, borrows_widePtrWf, hstkV, ?_⟩
          iintro #Hvv'
          ihave Hchk := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost ci.tid (Ms := ⊤)
            pc.env mv_v I.resolvedTy.ty hnsp0 $$ Hvv'
          iapply wpi_wand $$ Hchk
          iintro %u _; cases u; iexact Hvv'
        isplitl [Hraw_v]
        · unfold live_place_pts; iexists bs_v; isplitr; · ipureintro; exact hdec_v
          iframe Hraw_v Hvv_v
        isplitr; · iexact Hvv_v
        iintro ⟨Hpts_v', _⟩
        ihave HownPl' := hiffF.mpr $$ [Hpts_v' Hc_v Hna_v]
        · iexists mv_v; isplitl [Hpts_v']; · rw [hrF_ty]; iexact Hpts_v'
          iframe Hc_v Hna_v
        ihave Hcell' := Hcell_back $$ %v_src %(.borrowMut ℓ (.tuple [v0', v1'])) [] HownPl'
        · ipureintro
          rcases hi with rfl | rfl <;> rfl
        imod Href $$ %(.borrowMut ℓ (.tuple [v0', v1'])) Hcell' with ⟨Hf'', Ho1'''⟩
        imodintro
        iframe Hf'' Hp'
        isplitr; · ipureintro; rfl
        iintro %st_fin %hsr_fin
        iapply Hc' $$ HoS' Ho1'''
        ipureintro; exact hsr_fin
      · iframe Hlp1V Hinfo1 Haddr Hinb9 Hframe Hpool HownS_bot Hown1' Hcont'
    · iintro %lid %lty %_ ⟨HownS_bot, Hown1', Hcont'⟩
      iapply Hcont' $$ HownS_bot Hown1'

private theorem borrows_step_copy_var0_to_local {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    (hFuel : BundleFuelStable X86_64 pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    (hkrate : ctx.krate = borrowsCrate) (hptr : ctx.ptrSize = 8)
    {I : SemTyInterp X86_64 GF pc} (hI0 : ctx.κ.tyArgs[0]? = some I)
    (hCopyI : IsCopyInterp I)
    {rty0 : ResolvedTy}
    (hres0 : ctx.κ.resolvePoly? 0 false = .ok rty0)
    {sz0 : Size} {al0 : Align}
    (_hlay0 : I.resolvedTy.ty.layout? X86_64 = some (.Sized sz0 al0))
    (hpts_sz0 : I.resolvedTy.pointee.layout = .Sized sz0 al0)
    (hfree : I.resolvedTy.pointee.freeze = true)
    (hnsp0 : I.resolvedTy.ty.hasNoSafePtrs = true)
    (dst src : Nat)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.Assign
      { kind := .Local dst, ty := .TypeVar { depth := 0, id := 0 } }
      (.Use (.Copy { kind := .Local src, ty := .TypeVar { depth := 0, id := 0 } }) true) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hst_fr : st.th.curFrame = .ret fr)
    (idDst : AllocId) (baDst : Address)
    (idSrc : AllocId) (baSrc : Address)
    {v_src : LLBCVal}
    (hvsrc_ok : v_src ≠ .bot ∧ v_src.hasOuterLoan = false ∧ v_src.hasNoBot = true ∧
      v_src.hasNoOuterUnsafeCell = true ∧
      (I.resolvedTy.pointee.freeze = true ∨ v_src.hasNoOuterAdt = true)) :
    localPlace X86_64 fr src idSrc baSrc I.resolvedTy.ty sz0 al0 -∗
    localPlace X86_64 fr dst idDst baDst I.resolvedTy.ty sz0 al0 -∗
    alloc_info (T := X86_64) idDst .Stack baDst sz0 al0 -∗
    locOwn (GF := GF) ci.γf (.alloc idSrc) 0 v_src -∗
    locOwn (GF := GF) ci.γf (.alloc idDst) 0 .bot -∗
    ((locOwn (GF := GF) ci.γf (.alloc idSrc) 0 v_src -∗
      locOwn (GF := GF) ci.γf (.alloc idDst) 0 v_src -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F (.Assign
        { kind := .Local dst, ty := .TypeVar { depth := 0, id := 0 } }
        (.Use (.Copy { kind := .Local src, ty := .TypeVar { depth := 0, id := 0 } }) true) :: rest) post st) := by
  have hgp0 : getPolyTy? pc.bundle 0 = .ok (.TypeVar 0 0) := by rw [hbundle]; exact borrows_getPolyTy0 o
  have hres0_app : TyApp.resolve? X86_64 pc ctx.κ (TyApp.ofPoly ctx.κ 0) false 64 = .ok rty0 :=
    (TyApp.resolve?_ofPoly pc ctx.κ 0 false 64).trans hres0
  have hr0_eq := borrows_resolve_var0 ctx.κ hbundle hI0 hres0
  have hwf0_rty : rty0.ty.Wf X86_64 pc.env.prog := by rw [hr0_eq.1]; exact I.tyWf.1
  have hpt0_sz : rty0.pointee.layout.isSized = true := by rw [hr0_eq.2, hpts_sz0]; rfl
  have hpt0_fr : rty0.pointee.freeze = true := by rw [hr0_eq.2]; exact hfree
  have htr0 : TyApp.TraitRefsWf X86_64 pc.env.prog (TyApp.ofPoly ctx.κ 0) := TyApp.traitRefsWf_ofPoly ctx.κ 0
  have hnc0 : TyAppNoCycleStubs (TyApp.ofPoly ctx.κ 0) := tyAppNoCycleStubs_ofPoly ctx.κ 0
  have hiff0 := evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf ctx.κ htr0 hnc0 hres0_app hpt0_sz
    ci.γt (stackPlace idDst baDst) v_src hvsrc_ok.2.1 hvsrc_ok.2.2.1 hvsrc_ok.2.2.2.1 (Or.inl hpt0_fr)
  have hcopy0 : IsCopyPoly ctx.κ 0 := by
    unfold IsCopyPoly
    intro γt v
    have hrl := resolveList?_ofPoly_base ctx.κ (T := X86_64) (pc := pc) 64
    have htrs := resolveTraitArgs?_ofPoly_clause ctx.κ (T := X86_64) (pc := pc)
    have hlen0 : 0 < ctx.κ.tyArgs.length := (List.getElem?_eq_some_iff.mp hI0).1
    have harg0 : ((List.range ctx.κ.tyArgs.length).map TyApp.base)[0]? = some (.base 0) := by
      simp [hlen0]
    dsimp only [TyApp.ofPoly] at hres0_app ⊢
    rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, hres0_app, hrl, htrs, hgp0, beq_self_eq_true, ↓reduceIte]
    cases v with
    | bot => iintro %hf; exact False.elim hf
    | loanMut _ => iintro %hf; exact False.elim hf
    | loanShr _ _ => iintro %hf; exact False.elim hf
    | _ =>
      dsimp only
      split
      · rename_i a ha; rw [harg0] at ha; cases ha; rw [evalOwnNoAddr.eq_def]; simp only [hI0]
        exact hCopyI γt _
      · rename_i hn; rw [harg0] at hn; cases hn
  iintro #HlpSrc #HlpDst #HinfoDst HownSrc HownDst Hcont
  have hloc_ext : ∀ (idx : Nat) (id : AllocId) (ba : Address) (ty : _root_.MiniRust.Ty) (sz : Size) (al : Align),
      localPlace (GF := GF) X86_64 fr idx id ba ty sz al ⊢@{IProp GF}
        ⌜fr.func.locals.get ⟨mkName idx⟩ = some ty ∧
          fr.locals.get ⟨mkName idx⟩ = some { addr := ba, provenance := some (id, ()) }⌝ ∗
        alloc_info (T := X86_64) id .Stack ba sz al := by
    intro idx id ba ty sz al; unfold localPlace; exact .rfl
  icases hloc_ext src idSrc baSrc I.resolvedTy.ty sz0 al0 $$ HlpSrc with ⟨_, #HinfoSrc⟩
  icases hloc_ext dst idDst baDst I.resolvedTy.ty sz0 al0 $$ HlpDst with ⟨⟨%hftyDst, %hgetDst⟩, #HinfoDst_in⟩
  let Q_res : PolyPlaceExpr → IProp GF := fun _ =>
    iprop(locOwn (GF := GF) ci.γf (.alloc idSrc) 0 v_src ∗
      locOwn (GF := GF) ci.γf (.alloc idDst) 0 v_src ∗
      (locOwn (GF := GF) ci.γf (.alloc idSrc) 0 v_src -∗
        locOwn (GF := GF) ci.γf (.alloc idDst) 0 v_src -∗
        ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))
  have hnot_box : (∀ op, MiniRust.LLBC.Rvalue.Use
        (.Copy { kind := .Local src, ty := .TypeVar { depth := 0, id := 0 } }) true ≠
        .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate (.TypeVar { depth := 0, id := 0 }) = false ∨
        ∀ ref ptrOp extraOps,
          MiniRust.LLBC.Rvalue.Use
            (.Copy { kind := .Local src, ty := .TypeVar { depth := 0, id := 0 } }) true ≠
            .Aggregate (.Adt ref none none) (ptrOp :: extraOps)) := by
    refine ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩
  iapply (last_assign_simple' hnot_box Q_res)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi_inst⟩
  rw [hkrate, hptr] at hpl hrl
  have hmD_eq : mD = .Local dst := borrows_placeLowers_local hpl
  subst hmD_eq; cases hpi
  have hmR_eq : mR = .Load (.Local src) := by
    have huse := borrows_rvalueLowers_use hrl
    exact borrows_opLowers_copyLocal huse
  subst hmR_eq
  have hmmR_eq : mmR = .Load (.Local ⟨mkName src⟩) := borrows_valueInst_loadLocal hvi_inst
  subst hmmR_eq
  let P_st : IProp GF := iprop(localPlace X86_64 fr src idSrc baSrc I.resolvedTy.ty sz0 al0 ∗
    localPlace X86_64 fr dst idDst baDst I.resolvedTy.ty sz0 al0 ∗
    alloc_info (T := X86_64) idSrc .Stack baSrc sz0 al0 ∗
    alloc_info (T := X86_64) idDst .Stack baDst sz0 al0 ∗
    locOwn (GF := GF) ci.γf (.alloc idSrc) 0 v_src ∗
    locOwn (GF := GF) ci.γf (.alloc idDst) 0 .bot ∗
    (locOwn (GF := GF) ci.γf (.alloc idSrc) 0 v_src -∗
      locOwn (GF := GF) ci.γf (.alloc idDst) 0 v_src -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))
  have hval_wp : localPlace X86_64 fr src idSrc baSrc I.resolvedTy.ty sz0 al0 ∗
      alloc_info (T := X86_64) idSrc .Stack baSrc sz0 al0 ∗
      locOwn (GF := GF) ci.γf (.alloc idSrc) 0 v_src ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.Load (.Local ⟨mkName src⟩))
        (fun mv ty' => iprop(⌜ty' = I.resolvedTy.ty⌝ ∗
          locOwn (GF := GF) ci.γf (.alloc idSrc) 0 v_src ∗
          I.concretizes v_src mv ∗
          I.ownNoAddr ci.γt v_src)) := by
    iintro ⟨#HlpS, #HinfoS, HownS⟩
    iapply (lval_copy_noSafePtrs_root hFuel hSemWf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost
      ci.tid st.th (.Local ⟨mkName src⟩) _
      iprop(localPlace X86_64 fr src idSrc baSrc I.resolvedTy.ty sz0 al0 ∗
        alloc_info (T := X86_64) idSrc .Stack baSrc sz0 al0 ∗
        locOwn (GF := GF) ci.γf (.alloc idSrc) 0 v_src)) $$ [HownS]
    · iintro ⟨#HlpS', #HinfoS', HownS'⟩
      ihave HlpS_wp := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        (E := ⊤) (F := F) st.th fr src idSrc baSrc I.resolvedTy.ty sz0 al0 hst_fr $$ HlpS'
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [HownS'] HlpS_wp
      iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
      iexists idSrc, 0, v_src, baSrc, sz0, al0, rty0
      isplitr
      · ipureintro
        exact ⟨rfl, hr0_eq.1.symm, hres0, hwf0_rty, by rw [hr0_eq.1]; exact hnsp0, hcopy0,
          hvsrc_ok.2.1, hvsrc_ok.2.2.1, hvsrc_ok.2.2.2.1, hpt0_sz, Or.inl hpt0_fr⟩
      isplitr; · iexact HinfoS'
      isplitl [HownS']; · iexact HownS'
      iintro %mv HownS_keep #HcS HnaS
      irevert HnaS; dsimp only [ownValNoAddr]
      rw [borrows_var0_evalOwnNoAddr ctx.κ hbundle hI0 hres0 ci.γt hvsrc_ok.1 hvsrc_ok.2.1]
      iintro HnaS
      rw [hr0_eq.1, borrows_var0_concretizes ctx.κ hbundle hI0 hres0 v_src mv]
      isplitr; · ipureintro; rfl
      iframe HownS_keep HcS HnaS
    · iframe HlpS HinfoS HownS
  have hst_ent : P_st ⊢@{IProp GF}
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th (.Local ⟨mkName dst⟩)
        (fun p_dst ty_dst =>
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
            (.Load (.Local ⟨mkName src⟩))
            (fun mv_src ty_src => iprop(∃ id pty v_loc ba sz₀ al₀ hole t_dst rty_dst v_new,
              ⌜ty_dst = rty_dst.ty ∧ ty_dst = ty_src ∧ Target.WidePtrWf X86_64 ∧
                TyApp.TraitRefsWf X86_64 pc.env.prog t_dst ∧
                TyApp.resolve? X86_64 pc ctx.κ t_dst false 64 = .ok rty_dst ∧
                rty_dst.ty.Wf X86_64 pc.env.prog ∧
                v_new.hasOuterLoan = false ∧ v_new.hasNoBot = true ∧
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
                ⌜st.th = st.th⌝ ∗ Q_res (.Local dst))))) := by
    iintro ⟨#HlpS', #HlpD', #HinfoS', #HinfoD', HownS', HownD', Hcont'⟩
    ihave HlpD_wp := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      (E := ⊤) (F := F) st.th fr dst idDst baDst I.resolvedTy.ty sz0 al0 hst_fr $$ HlpD'
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HownS' HownD' Hcont'] HlpD_wp
    iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
    ihave Hval_res := hval_wp $$ [HownS']
    · iframe HlpS' HinfoS' HownS'
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HownD' Hcont'] Hval_res
    iintro %mv %tym ⟨%htym, HownS_keep, #Hconc_I, Hna_I⟩; subst htym
    iexists idDst, 0, .bot, baDst, sz0, al0, [], (TyApp.ofPoly ctx.κ 0), rty0, v_src
    isplitr
    · ipureintro
      exact ⟨hr0_eq.1.symm, rfl, borrows_widePtrWf, htr0, hres0_app, hwf0_rty,
        hvsrc_ok.2.1, hvsrc_ok.2.2.1, hvsrc_ok.2.2.2.1, hpt0_sz, Or.inl hpt0_fr⟩
    isplitr; · iexact HinfoD'
    isplitr; · iapply HasHolePlace_nil
    isplitl [HownD']; · iexact HownD'
    isplitr
    · rw [show concretizesApp ctx.κ (TyApp.ofPoly ctx.κ 0) v_src mv 64 = concretizesPoly ctx.κ 0 v_src mv from rfl,
        borrows_var0_concretizes ctx.κ hbundle hI0 hres0 v_src mv]
      iexact Hconc_I
    isplitl [Hna_I]
    · rw [borrows_var0_evalOwnNoAddr ctx.κ hbundle hI0 hres0 ci.γt hvsrc_ok.1 hvsrc_ok.2.1]
      iexact Hna_I
    iintro %v_dst' %hset_dst HownD''
    have : v_dst' = v_src := by cases hset_dst; rfl
    subst this
    isplitr; · ipureintro; rfl
    dsimp only [Q_res]; iframe HownS_keep HownD'' Hcont'
  have hret_flag : (rvalueNeedsRetag (MiniRust.LLBC.Rvalue.Use
        (.Copy { kind := .Local src, ty := .TypeVar { depth := 0, id := 0 } }) true) &&
      !tyDefinitelyNoRetag ctx.krate (.TypeVar { depth := 0, id := 0 })) = true := by
    rw [hkrate]; rfl
  rw [hret_flag]; simp only [↓reduceIte]
  ihave Hst_assign := lstmt_assign_loc_uninit_hole hFuel hSemWf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (F₁ := F) (F₂ := F) (F₃ := F) st.th (.Local ⟨mkName dst⟩)
    (.Load (.Local ⟨mkName src⟩))
    (fun th1 => iprop(⌜th1 = st.th⌝ ∗ Q_res (.Local dst))) P_st hst_ent $$
    [HownSrc HownDst Hcont]
  · dsimp only [P_st]; iframe HlpSrc HlpDst HinfoSrc HinfoDst_in HownSrc HownDst Hcont
  iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid (F₁ := F) (F₂ := F)) $$ [] Hst_assign
  iintro %th1 ⟨%hth1, HownS', HownD', Hcont'⟩; subst hth1
  isplitr; · ipureintro; rfl
  isplitl [HownS' HownD' Hcont']; · dsimp only [Q_res]; iframe HownS' HownD' Hcont'
  · isplit
    · iintro %mmDestV %thV %⟨hpiV, hsameV⟩ ⟨HownS', HownD', Hcont'⟩
      have hmmDV_eq : mmDestV = .Local ⟨mkName dst⟩ := by cases hpiV; rfl
      subst hmmDV_eq
      rcases hsameV with ⟨cV, f1V, f2V, uV, h1V, h2V, hfnV, hlocV, _⟩
      rw [h1V, Thread.curFrame_append_singleton] at hst_fr; cases hst_fr
      have hcurV : thV.curFrame = .ret f2V := by rw [h2V, Thread.curFrame_append_singleton]
      have hftyV : f2V.func.locals.get ⟨mkName dst⟩ = some I.resolvedTy.ty := by rw [hfnV]; exact hftyDst
      have hgetV : f2V.locals.get ⟨mkName dst⟩ = some { addr := baDst, provenance := some (idDst, ()) } := by
        rw [hlocV]; exact hgetDst
      have hstkV : ∃ init frame, thV.stack = init ++ [frame] := ⟨cV, f2V, congrArg Thread.stack h2V⟩
      unfold LStmtWP
      iintro Hframe Hpool
      iapply (wpi_fupd _).mpr
      iapply (iwp_evalStatement_validate_live (threadWP pc.env TermPost) NoErrPost ci.tid thV pc.env
        (.Local ⟨mkName dst⟩) false
        (fun th2 => iprop(|={⊤}=> LLBCFrame ctx.κ ci.γt ci.γf ∗ NaPool ci.γt F ∗ ⌜th2 = thV⌝ ∗
          (∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')))
        iprop(alloc_info (T := X86_64) idDst .Stack baDst sz0 al0 ∗
          LLBCFrame ctx.κ ci.γt ci.γf ∗ NaPool ci.γt F ∗
          locOwn (GF := GF) ci.γf (.alloc idDst) 0 v_src ∗
          locOwn (GF := GF) ci.γf (.alloc idSrc) 0 v_src ∗
          (locOwn (GF := GF) ci.γf (.alloc idSrc) 0 v_src -∗
            locOwn (GF := GF) ci.γf (.alloc idDst) 0 v_src -∗
            ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st'))
        ?_) $$ [Hframe Hpool HownD' HownS' Hcont']
      · iintro ⟨#HinfoDst_v, Hf, Hp, HoD', HoS', Hc'⟩
        ihave HlpV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          (E := ⊤) (F := F) thV f2V dst idDst baDst I.resolvedTy.ty sz0 al0 hcurV $$ []
        · unfold localPlace; isplitr; · ipureintro; exact ⟨hftyV, hgetV⟩
          iexact HinfoDst_v
        ihave Hwplp := LPlaceWP_elim ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid $$ HlpV Hf Hp
        iapply (wpi_fupd _).mpr
        iapply wpi_wand $$ Hwplp [HoD' HoS' Hc']
        iintro %res ⟨%hthV_eq, Hf', Hp', %hpV, %htyV⟩
        rcases res with ⟨⟨pV, tyV⟩, thV1⟩; dsimp only at hthV_eq hpV htyV; subst hthV_eq hpV htyV
        imod LLBCFrame.loc_acc ctx.κ ci.γt ci.γf (.alloc idDst) 0 v_src $$ HoD' Hf' with ⟨Hcell, Href⟩
        icases locCells_stack_hole_acc ctx.κ ci.γt (baseAddr := baDst) $$ [] [] Hcell with ⟨HownPl, Hcell_back⟩
        · iexact HinfoDst_v
        · iapply HasHolePlace_nil
        irevert HownPl; rw [hiff0.to_eq]; iintro ⟨%mv_v, Hpts_v, Hc_v, Hna_v⟩
        irevert Hpts_v; rw [hr0_eq.1]; iintro Hpts_v
        icases live_place_pts_decode pc.env (stackPlace idDst baDst) (.own 1) mv_v I.resolvedTy.ty $$ Hpts_v with
          ⟨%bs_v, %hdec_v, Hraw_v, #Hvv_v⟩
        imodintro
        iexists mv_v, iprop(val_valid X86_64 pc.env mv_v I.resolvedTy.ty)
        isplitr
        · ipureintro; refine ⟨I.tyWf.1, borrows_widePtrWf, hstkV, ?_⟩
          iintro #Hvv'
          ihave Hchk := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost ci.tid (Ms := ⊤)
            pc.env mv_v I.resolvedTy.ty hnsp0 $$ Hvv'
          iapply wpi_wand $$ Hchk
          iintro %u _; cases u; iexact Hvv'
        isplitl [Hraw_v]
        · unfold live_place_pts; iexists bs_v; isplitr; · ipureintro; exact hdec_v
          iframe Hraw_v Hvv_v
        isplitr; · iexact Hvv_v
        iintro ⟨Hpts_v', _⟩
        ihave HownPl' := hiff0.mpr $$ [Hpts_v' Hc_v Hna_v]
        · iexists mv_v; isplitl [Hpts_v']; · rw [hr0_eq.1]; iexact Hpts_v'
          iframe Hc_v Hna_v
        ihave Hcell' := Hcell_back $$ %v_src %v_src [] HownPl'
        · ipureintro; rfl
        imod Href $$ %v_src Hcell' with ⟨Hf'', HoD''⟩
        imodintro
        iframe Hf'' Hp'
        isplitr; · ipureintro; rfl
        iintro %st_fin %hsr_fin
        iapply Hc' $$ HoS' HoD''
        ipureintro; exact hsr_fin
      · iframe HinfoDst_in Hframe Hpool HownD' HownS' Hcont'
    · iintro %lid %lty %_ ⟨HownS', HownD', Hcont'⟩
      iapply Hcont' $$ HownS' HownD'

noncomputable def swapPairSpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (κ : InstCtx X86_64 GF pc sem) (Guard : MrPlace → LLBCVal → LLBCVal → IProp GF) : LFnSpec GF :=
  { Pre := fun γt args => iprop(∃ (p_target : MrPlace) (v0 v1 : LLBCVal) (mv : MrValue)
        (rty9 rty10 : ResolvedTy) (sz9 : Size) (al9 : Align),
      ⌜κ.resolvePoly? 9 false = .ok rty9 ∧
        κ.resolvePoly? 10 false = .ok rty10 ∧
        rty9.pointee.layout = .Sized sz9 al9 ∧
        args = [(.Ptr p_target.ptr, rty10.ty)] ∧
        p_target.aligned = true ∧ p_target.ptr.metadata = none ∧
        al9.isAligned p_target.ptr.thin_pointer.addr = true ∧
        SpecInt.inBounds (p_target.ptr.thin_pointer.addr + sz9.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
        0 < p_target.ptr.thin_pointer.addr ∧
        v0 ≠ .bot ∧ v1 ≠ .bot ∧
        v0.hasOuterLoan = false ∧ v1.hasOuterLoan = false ∧
        v0.hasNoBot = true ∧ v1.hasNoBot = true ∧
        v0.hasNoOuterUnsafeCell = true ∧ v1.hasNoOuterUnsafeCell = true⌝ ∗
      live_place_pts X86_64 pc.env p_target (.own 1) mv rty9.ty ∗
      live_place_inbounds X86_64 p_target sz9 ∗
      concretizesPoly κ 9 (.tuple [v0, v1]) mv ∗
      ownValNoAddr κ γt 9 (.tuple [v0, v1]) ∗
      Guard p_target v0 v1)
    Post := fun γt rv => iprop(∃ (p_target : MrPlace) (v0 v1 : LLBCVal) (mv : MrValue)
        (rty9 : ResolvedTy) (sz9 : Size),
      ⌜rv = unitValue ∧ κ.resolvePoly? 9 false = .ok rty9⌝ ∗
      live_place_pts X86_64 pc.env p_target (.own 1) mv rty9.ty ∗
      live_place_inbounds X86_64 p_target sz9 ∗
      concretizesPoly κ 9 (.tuple [v1, v0]) mv ∗
      ownValNoAddr κ γt 9 (.tuple [v1, v0]) ∗
      Guard p_target v0 v1) }

/-- Verified polymorphic structured LLBC AST specification for `swap_pair<T: Copy>(p: &mut Pair<T>)`
    (`fd 2`), parameterized over an arbitrary `LayoutOracle` `o` and `pc.env.prog` for any `IsCopyInterp`,
    sized, `Freeze`, `hasNoSafePtrs` semantic type `I`. -/
theorem swapPair_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (hFuel : BundleFuelStable X86_64 pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    (hsem1 : sem.adtEnv 1 = none)
    (κ : InstCtx X86_64 GF pc sem) {I : SemTyInterp X86_64 GF pc}
    (hres_unit : resolvePolyTy? X86_64 pc.bundle κ.monoEnv 3 = .ok unitTy)
    (hI0 : κ.tyArgs[0]? = some I)
    (hCopyI : IsCopyInterp I)
    (hSized0 : I.resolvedTy.pointee.layout.isSized = true)
    (hfree : I.resolvedTy.pointee.freeze = true)
    (hnsp : I.resolvedTy.ty.hasNoSafePtrs = true)
    {tbl : MonoTables} {mfn : Function}
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl swapPairPf κ.monoEnv mfn)
    (TermPost : TerminationInfo → IProp GF)
    (Guard : MrPlace → LLBCVal → LLBCVal → IProp GF) :
    ⊢@{IProp GF} lfn_wp pc TermPost mfn (swapPairSpec pc sem κ Guard) := by
  have hlower_pc : AstFunLowered borrowsCrate 8 pc.bundle swapPairFd swapPairPf := by
    rw [hbundle]; exact swapPair_lowered o
  let ctx : AstFunCtx X86_64 GF pc sem :=
    AstFunCtx.ofStandard κ tbl borrowsCrate 8 swapPairFd swapPairSb swapPairPf mfn
      borrows_widePtrWf rfl hlower_pc hstd swapPair_noDrop
  have hloc0_ok := hstd.locals_ok 0 3 (by decide)
  rcases hloc0_ok with ⟨rty3, hres3, hmfn_l0⟩
  have hloc1_ok := hstd.locals_ok 1 10 (by decide)
  rcases hloc1_ok with ⟨rty10, hres10, hmfn_l1⟩
  have hloc2_ok := hstd.locals_ok 2 0 (by decide)
  rcases hloc2_ok with ⟨rty0, hres0, hmfn_l2⟩
  have hloc3_ok := hstd.locals_ok 3 0 (by decide)
  rcases hloc3_ok with ⟨rty0', hres0', hmfn_l3⟩
  have hrty0_eq : rty0' = rty0 := by rw [hres0] at hres0'; cases hres0'; rfl
  rw [hrty0_eq] at hmfn_l3
  have hloc4_ok := hstd.locals_ok 4 0 (by decide)
  rcases hloc4_ok with ⟨rty0'', hres0'', hmfn_l4⟩
  have hrty0_eq2 : rty0'' = rty0 := by rw [hres0] at hres0''; cases hres0''; rfl
  rw [hrty0_eq2] at hmfn_l4
  have hres3_inst : ctx.κ.resolvePoly? 3 false = .ok rty3 := hres3
  have hres10_inst : ctx.κ.resolvePoly? 10 false = .ok rty10 := hres10
  have hres0_inst : ctx.κ.resolvePoly? 0 false = .ok rty0 := hres0
  have hr3_unit : rty3.ty = unitTy := by
    have h := hres_unit
    unfold resolvePolyTy? at h
    rw [hres3] at h
    exact Except.ok.inj h
  rw [hr3_unit] at hmfn_l0
  have hlay_unit : unitTy.layout? X86_64 = some (.Sized sz0 al0) := borrows_unit_layout
  have hwf_unit : unitTy.Wf X86_64 pc.env.prog := borrows_unit_wf pc.env.prog
  have hgp9 : getPolyTy? pc.bundle 9 = .ok (.Adt 1 [0] [] [5, 7]) := by rw [hbundle]; exact borrows_getPolyTy9 o
  have hgp10 : getPolyTy? pc.bundle 10 = .ok (.Ref .Mutable 9) := by rw [hbundle]; exact borrows_getPolyTy10 o
  have hr0_eq := borrows_resolve_var0 ctx.κ hbundle hI0 hres0_inst
  have hwf0 : rty0.ty.Wf X86_64 pc.env.prog := by rw [hr0_eq.1]; exact I.tyWf.1
  have hpts_sz0_ex : ∃ sz0' al0', I.resolvedTy.pointee.layout = .Sized sz0' al0' := by
    cases hpt_eq : I.resolvedTy.pointee.layout with
    | Sized s a => exact ⟨s, a, rfl⟩
    | _ => simp [hpt_eq, LayoutStrategy.isSized] at hSized0
  rcases hpts_sz0_ex with ⟨sz0', al0', hpts_sz0⟩
  have hlay0 : I.resolvedTy.ty.layout? X86_64 = some (.Sized sz0' al0') := by
    rw [I.tyWf.layout_eq, hpts_sz0]
  have hlay0' : rty0.ty.layout? X86_64 = some (.Sized sz0' al0') := by rw [hr0_eq.1]; exact hlay0
  change ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn (swapPairSpec pc sem κ Guard)
  iapply (lfn_wp_of_AstFun_entryReg_ctx ctx TermPost (swapPairSpec pc sem κ Guard) iprop(emp))
  · intro ci ret_ptr arg_ptrs args hap_len hargs_len
    iintro _ Hpre
    iunfold swapPairSpec at Hpre
    icases Hpre with ⟨%p_target, %v0, %v1, %mv, %rty9, %rty10', %sz9, %al9,
      %⟨hres9, hres10', hpt9, hargs_eq, hal9_a, hal9_m, hal9_al, hbaT_inb, hbaT_pos,
        hv0_ne, hv1_ne, hv0_no, hv1_no, hv0_bot, hv1_bot, hv0_uc, hv1_uc⟩,
      Hpts_p, #Hinb9, Hconc_in, Hna_in, Hguard⟩
    have hal9_target : p_target.aligned = true ∧ p_target.ptr.metadata = none ∧
        al9.isAligned p_target.ptr.thin_pointer.addr = true := ⟨hal9_a, hal9_m, hal9_al⟩
    have hr10_eq : rty10' = rty10 := by
      change resolvePoly? X86_64 pc.bundle κ.monoEnv 10 false = .ok rty10' at hres10'
      rw [hres10] at hres10'; cases hres10'; rfl
    rw [hr10_eq] at hargs_eq
    subst hargs_eq
    have hres9_inst : ctx.κ.resolvePoly? 9 false = .ok rty9 := hres9
    have hsz9_inb : SpecInt.inBounds sz9.bytes .Signed (Target.ptrSize X86_64) = true := by
      have hpwf := (InstCtx.resolvePoly?_wf ctx.κ hres9_inst).pointee_wf
      unfold PointeeInfo.checkWf at hpwf; rw [hpt9] at hpwf
      simp only [LayoutStrategy.checkWf, ensureWfPure, bind, Except.bind] at hpwf
      cases hvs : Target.validSize X86_64 sz9 <;> simp [hvs] at hpwf
      exact hvs
    obtain ⟨off0, off1, head, rTraits', htup, hwf9, hlay9_sz, hfr9_imp, _hnsp9_imp, hct9, hal_pair⟩ :=
      borrows_pair_struct_info ctx.κ hbundle hgp9 hI0 hres0_inst hres9_inst hpts_sz0 hpt9
    have hr9_fr : rty9.pointee.freeze = true := hfr9_imp hfree
    rcases borrows_resolve_refMut9 ctx.κ hbundle hpt9 hres9_inst hres10_inst with
      ⟨hr10_ty, _hpt10_sz, _hpt10_fr, hwf10⟩
    have hlay10_sz : Ty.layout? X86_64 rty10.ty = some (.Sized sz8 al8) := by
      rw [(InstCtx.resolvePoly?_wf ctx.κ hres10_inst).layout_eq, _hpt10_sz]
    have ⟨hoff0_le, hoff1_le⟩ : off0 ≤ sz9 ∧ off1 ≤ sz9 := by
      obtain ⟨hf_wf, _⟩ := Ty.wf_tuple_none X86_64 pc.env.prog [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] head (htup ▸ hwf9)
      have hhead_al : head.headSizeAndAlign = (sz9, al9) := by rw [htup] at hlay9_sz; cases hlay9_sz; rfl
      have hle_end : head.«end».raw ≤ sz9.raw := by
        have h := Size.le_alignTo head.«end» head.align
        change head.«end».raw ≤ head.headSizeAndAlign.1.raw at h
        rw [hhead_al] at h; exact h
      obtain ⟨_, fsz0, fal0, hfl0, hfb0⟩ := hf_wf (off0, I.resolvedTy.ty) (by simp)
      obtain ⟨_, fsz1, fal1, hfl1, hfb1⟩ := hf_wf (off1, I.resolvedTy.ty) (by simp)
      rw [hlay0] at hfl0 hfl1; cases hfl0; cases hfl1
      dsimp only at hfb0 hfb1
      exact ⟨by change off0.raw ≤ sz9.raw; omega, by change off1.raw ≤ sz9.raw; omega⟩
    let D : IProp GF := iprop(live_place_pts X86_64 pc.env p_target (.own 1) mv rty9.ty ∗
      live_place_inbounds X86_64 p_target sz9)
    iexists D
    isplitr
    · ipureintro
      change AstEntryDerefAll pc TermPost ci.tid mfn D mfn.args _
      rw [hstd.args_eq]
      refine ⟨rty10.ty, hmfn_l1, hwf10, rfl, Or.inr ?_, trivial⟩
      iintro ⟨Hp_d, #Hinb_d⟩
      have hsafe10 : (PtrType.Ref .Mutable rty9.pointee).safePointee = some rty9.pointee := rfl
      have hpsz9 : pc.env.computeSize rty9.pointee.layout p_target.ptr.metadata = .ret sz9 := by
        rw [hpt9]; unfold GlobalEnv.computeSize; rw [hal9_m]; rfl
      conv in (pc.env.checkValueDerefLang _ _) => rw [hr10_ty]
      ihave Hcd := iwp_checkValueDerefLang_ptr_live (threadWP pc.env TermPost) NoErrPost ci.tid
        pc.env p_target (.own 1) mv rty9.ty (.Ref .Mutable rty9.pointee) rty9.pointee sz9 al9
        hsafe10 hpsz9 hlay9_sz $$ [Hp_d]
      · iframe Hp_d Hinb_d
      · iapply wpi_wand $$ Hcd
        iintro %u Hres; cases u; dsimp only [D]; iframe Hres Hinb_d
    isplitl [Hpts_p]
    · dsimp only [D]; iframe Hpts_p Hinb9
    iintro %fr0 %st0 %hp Hef0 Hret Hargs HtokRet ⟨Hpts_p, _⟩
    have hap1 : arg_ptrs.length = 1 := hap_len
    rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hap1
    have hmfn_args : ctx.mfn.args = [⟨mkName 1⟩] := hstd.args_eq
    irevert Hargs; rw [hmfn_args]; iintro Hargs
    iunfold live_frame_args_pts at Hargs
    irevert Hargs; dsimp only [listSep, List.zip_cons_cons, List.zip_nil_right]; iintro Hargs
    icases Hargs with ⟨Ha1, _⟩
    iunfold live_frame_arg_pts at Ha1
    icases Ha1 with ⟨%id1, %sz1', %al1', %ty1', %⟨hget1, hfty1, _, hprov1, hba1_pos, hal1, hlay1, hba1_inb⟩, Htok1, Hp1⟩
    have hfty1' : ty1' = rty10.ty := by
      have h1 : fr0.func.locals.get ⟨mkName 1⟩ = some rty10.ty := by rw [hp.2.1]; exact hmfn_l1
      rw [h1] at hfty1; cases hfty1; rfl
    subst hfty1'
    rw [hlay10_sz] at hlay1; cases hlay1
    have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
      cases p1; exact congrArg (ThinPointer.mk _) hprov1
    have hmfn_ret : ctx.mfn.ret = ⟨mkName 0⟩ := hstd.ret_eq
    have hret_ty_eq : ci.callee_ret_ty = unitTy :=
      Option.some.inj (Eq.symm ((show ctx.mfn.locals.get ctx.mfn.ret = some unitTy by
        rw [hmfn_ret]; exact hmfn_l0).symm.trans ci.hret_ty))
    iunfold live_frame_ret_pts at Hret
    icases Hret with ⟨%id0, %sz0_ret, %al0_ret, %⟨hget0, hprov0, _, _, hlay0_ret, _⟩, Htok0, Hp0⟩
    rw [hret_ty_eq, hlay_unit] at hlay0_ret; cases hlay0_ret
    have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
    irevert Hp0; rw [hret_ty_eq, hret_eq, borrows_stackPlace_widen_eq]; iintro Hun0
    irevert Hp1; dsimp only; rw [hp1_eq, borrows_stackPlace_widen_eq]; iintro Hp1
    icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr sz0 al0 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
    icases stackSlotTok_extract_info id1 .Stack p1.addr sz8 al8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
    have hloc0_get : fr0.locals.get ⟨mkName 0⟩ = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [← hret_eq, ← hmfn_ret, ← hp.2.1]; exact hget0
    have hloc1_get : fr0.locals.get ⟨mkName 1⟩ = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [← hp1_eq]; exact hget1
    have hperm0 : fr0.locals.entries.Perm [(⟨mkName 0⟩, ret_ptr), (⟨mkName 1⟩, p1)] := by
      have hp_perm := hp.2.2.2.2.1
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
    have hget4_none0 : fr0.locals.get ⟨mkName 4⟩ = none :=
      localName_specMap_get_none_of_perm hperm0 (fun p hpm => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hpm
        rcases hpm with h | h <;> rw [h] <;> dsimp only <;> decide)
    have hownPl_p : live_place_pts X86_64 pc.env p_target (.own 1) mv rty9.ty ∗
        concretizesPoly ctx.κ 9 (.tuple [v0, v1]) mv ∗
        ownValNoAddr ctx.κ ci.γt 9 (.tuple [v0, v1]) ⊢@{IProp GF}
        ownValPlace ctx.κ ci.γt p_target 9 (.tuple [v0, v1]) := by
      have hres9_app : TyApp.resolve? X86_64 pc ctx.κ (TyApp.ofPoly ctx.κ 9) false 64 = .ok rty9 :=
        (TyApp.resolve?_ofPoly pc ctx.κ 9 false 64).trans hres9_inst
      have hno12 : (LLBCVal.tuple [v0, v1]).hasOuterLoan = false := by
        simp [LLBCVal.hasOuterLoan, hv0_no, hv1_no]
      have hbot12 : (LLBCVal.tuple [v0, v1]).hasNoBot = true := by
        simp [LLBCVal.hasNoBot, hv0_bot, hv1_bot]
      have huc12 : (LLBCVal.tuple [v0, v1]).hasNoOuterUnsafeCell = true := by
        simp [LLBCVal.hasNoOuterUnsafeCell, hv0_uc, hv1_uc]
      have hadt12 : rty9.pointee.freeze = true ∨ (LLBCVal.tuple [v0, v1]).hasNoOuterAdt = true := Or.inl hr9_fr
      have hiff9 := evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf ctx.κ
        (TyApp.traitRefsWf_ofPoly ctx.κ 9) (tyAppNoCycleStubs_ofPoly ctx.κ 9)
        hres9_app (by rw [hpt9]; rfl) ci.γt p_target (.tuple [v0, v1]) hno12 hbot12 huc12 hadt12
      iintro ⟨Hp, Hc, Hna⟩
      unfold ownValPlace; rw [hiff9.to_eq]
      iexists mv; unfold concretizesPoly ownValNoAddr at *; iframe Hp Hc Hna
    imod loanAddrTok_alloc_cofinite (GF := GF) ([] : List Loan) p_target with ⟨%ℓ, _, #Haddr⟩
    have hnone1 : Iris.Std.get? (∅ : RtLocMap GhostSlotVal) (RtLoc.alloc id1) = none := rfl
    imod (astEntry_insert_stack_slot ctx ci ∅ hnone1 hres10_inst hlay10_sz (v := .borrowMut ℓ (.tuple [v0, v1]))) $$
        Hef0 Htok1 [Hp1 Hpts_p Hconc_in Hna_in] with ⟨Hef1, Hown1⟩
    · rw [ownValPlace_refMut ctx.κ hres10_inst hgp10 ci.γt (stackPlace id1 p1.addr) ℓ (.tuple [v0, v1])]
      iexists p_target
      iframe Hp1 Haddr
      irevert Hconc_in Hna_in
      rw [show κ = ctx.κ from rfl]
      iintro Hconc_in Hna_in
      iapply hownPl_p; iframe Hpts_p Hconc_in Hna_in
    imodintro
    iexists _
    isplitl [Hef1]; · iexact Hef1
    have hal_tupT : tupleFieldsAligned X86_64 p_target [(off0, I.resolvedTy.ty), (off1, I.resolvedTy.ty)] = true :=
      (hal_pair p_target hal9_a hal9_al).1
    have hv0_ok : v0 ≠ .bot ∧ v0.hasOuterLoan = false ∧ v0.hasNoBot = true ∧ v0.hasNoOuterUnsafeCell = true ∧
        (I.resolvedTy.pointee.freeze = true ∨ v0.hasNoOuterAdt = true) :=
      ⟨hv0_ne, hv0_no, hv0_bot, hv0_uc, Or.inl hfree⟩
    have hv1_ok : v1 ≠ .bot ∧ v1.hasOuterLoan = false ∧ v1.hasNoBot = true ∧ v1.hasNoOuterUnsafeCell = true ∧
        (I.resolvedTy.pointee.freeze = true ∨ v1.hasNoOuterAdt = true) :=
      ⟨hv1_ne, hv1_no, hv1_bot, hv1_uc, Or.inl hfree⟩
    have hctx_argc : ctx.sb.argCount = 1 := rfl
    have hctx_locs : ctx.pf.locals = [(0, 3), (1, 10), (2, 0), (3, 0), (4, 0)] := rfl
    ast_unfold_body
    -- [0] StorageLive 0 (skip)
    iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) (by rw [hctx_argc]; decide))
    iintro %st1 %hst1
    have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
      rw [hst1]; exact hp.1
    -- [1] StorageLive 2
    iapply (last_storageLive_fresh' (by rw [hctx_argc]; decide) (by rw [hctx_locs]; decide) hres0_inst hlay0' hwf0)
    iintro %fr_sl2 %⟨hst_sl2, _, _⟩
    have hfr_sl2_eq : fr_sl2 = fr0 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl2.symm.trans hst1_th)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    isplitr; · ipureintro; rw [hfr_sl2_eq]; exact hget2_none
    iintro %id2 %ba2 %fr2 %st2 %⟨_, _, _, _, hfn2, hloc2_ins, hother2, hst2_th⟩ #Hlp2 Hown2
    irevert Hlp2; rw [hr0_eq.1]; iintro #Hlp2
    have hloc1_2 : fr2.locals.get ⟨mkName 1⟩ = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hother2 ⟨mkName 1⟩ (by decide), hfr_sl2_eq]; exact hloc1_get
    have hloc0_2 : fr2.locals.get ⟨mkName 0⟩ = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [hother2 ⟨mkName 0⟩ (by decide), hfr_sl2_eq]; exact hloc0_get
    have hget3_none2 : fr2.locals.get ⟨mkName 3⟩ = none := by
      rw [hother2 ⟨mkName 3⟩ (by decide), hfr_sl2_eq]; exact hget3_none0
    have hget4_none2 : fr2.locals.get ⟨mkName 4⟩ = none := by
      rw [hother2 ⟨mkName 4⟩ (by decide), hfr_sl2_eq]; exact hget4_none0
    have hlp1_2_ent : alloc_info (T := X86_64) id1 .Stack p1.addr sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr2 1 id1 p1.addr rty10.ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn2]; exact hmfn_l1, hloc1_2⟩
      · iexact H
    ihave #Hlp1_2 := hlp1_2_ent $$ Hinfo1
    ihave #Hlp2_cp := Hlp2
    iunfold localPlace at Hlp2_cp
    icases Hlp2_cp with ⟨⟨%hfty2_fr2, %hloc2_fr2⟩, #Hinfo2⟩
    -- [2] _2 := Copy((*_1).f0)
    have hcur2 : st2.th.curFrame = .ret fr2 := by rw [hst2_th, Thread.curFrame_append_singleton]
    iapply (borrows_step_copy_borrowMutField_to_local hFuel hSemWf hbundle rfl rfl hsem1 hI0 hCopyI
      hres0_inst hres9_inst hres10_inst htup hwf9 hlay0 hlay9_sz (by rw [hpt9]) hsz9_inb hr9_fr hct9 hfree hnsp
      2 0 (.inl rfl) rfl hoff0_le fr2 hcur2 id2 ba2 id1 p1.addr ℓ p_target hal9_target hbaT_inb hbaT_pos
      hal_tupT (v0 := v0) (v1 := v1) (vi := v0) rfl hv0_ok hv1_ok hv0_ok hpts_sz0)
      $$ Hlp1_2 Hlp2 Hinfo2 Haddr Hinb9 Hown2 Hown1
    iintro Hown2_v0 Hown1 %st3 %hst3
    rcases borrows_sameRuntime_frame hst3 hst2_th with ⟨fr3, hst3_th, hfn3, hloc3⟩
    -- [3] StorageLive 3
    iapply (last_storageLive_fresh' (by rw [hctx_argc]; decide) (by rw [hctx_locs]; decide) hres0_inst hlay0' hwf0)
    iintro %fr_sl3 %⟨hst_sl3, _, _⟩
    have hfr_sl3_eq : fr_sl3 = fr3 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl3.symm.trans hst3_th)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    isplitr; · ipureintro; rw [hfr_sl3_eq, hloc3]; exact hget3_none2
    iintro %id3 %ba3 %fr4 %st4 %⟨_, _, _, hsort4, hfn4, hloc4_ins, hother4, hst4_th⟩ #Hlp3 Hown3
    irevert Hlp3; rw [hr0_eq.1]; iintro #Hlp3
    have hloc1_4 : fr4.locals.get ⟨mkName 1⟩ = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hother4 ⟨mkName 1⟩ (by decide), hfr_sl3_eq, hloc3]; exact hloc1_2
    have hloc2_4 : fr4.locals.get ⟨mkName 2⟩ = some { addr := ba2, provenance := some (id2, ()) } := by
      rw [hother4 ⟨mkName 2⟩ (by decide), hfr_sl3_eq, hloc3]; exact hloc2_fr2
    have hloc0_4 : fr4.locals.get ⟨mkName 0⟩ = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [hother4 ⟨mkName 0⟩ (by decide), hfr_sl3_eq, hloc3]; exact hloc0_2
    have hget4_none4 : fr4.locals.get ⟨mkName 4⟩ = none := by
      rw [hother4 ⟨mkName 4⟩ (by decide), hfr_sl3_eq, hloc3]; exact hget4_none2
    have hlp1_4_ent : alloc_info (T := X86_64) id1 .Stack p1.addr sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr4 1 id1 p1.addr rty10.ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn4]; exact hmfn_l1, hloc1_4⟩
      · iexact H
    ihave #Hlp1_4 := hlp1_4_ent $$ Hinfo1
    ihave #Hlp3_cp := Hlp3
    iunfold localPlace at Hlp3_cp
    icases Hlp3_cp with ⟨⟨_, %hloc3_fr4⟩, #Hinfo3⟩
    -- [4] _3 := Copy((*_1).f1)
    have hcur4 : st4.th.curFrame = .ret fr4 := by rw [hst4_th, Thread.curFrame_append_singleton]
    iapply (borrows_step_copy_borrowMutField_to_local hFuel hSemWf hbundle rfl rfl hsem1 hI0 hCopyI
      hres0_inst hres9_inst hres10_inst htup hwf9 hlay0 hlay9_sz (by rw [hpt9]) hsz9_inb hr9_fr hct9 hfree hnsp
      3 1 (.inr rfl) rfl hoff1_le fr4 hcur4 id3 ba3 id1 p1.addr ℓ p_target hal9_target hbaT_inb hbaT_pos
      hal_tupT (v0 := v0) (v1 := v1) (vi := v1) rfl hv0_ok hv1_ok hv1_ok hpts_sz0)
      $$ Hlp1_4 Hlp3 Hinfo3 Haddr Hinb9 Hown3 Hown1
    iintro Hown3_v1 Hown1 %st5 %hst5
    rcases borrows_sameRuntime_frame hst5 hst4_th with ⟨fr5, hst5_th, hfn5, hloc5⟩
    have hlp1_5_ent : alloc_info (T := X86_64) id1 .Stack p1.addr sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr5 1 id1 p1.addr rty10.ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn5, hfn4]; exact hmfn_l1, by rw [hloc5]; exact hloc1_4⟩
      · iexact H
    ihave #Hlp1_5 := hlp1_5_ent $$ Hinfo1
    have hlp3_5_ent : alloc_info (T := X86_64) id3 .Stack ba3 sz0' al0' ⊢@{IProp GF}
        localPlace X86_64 fr5 3 id3 ba3 I.resolvedTy.ty sz0' al0' := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn5, hfn4, ← hr0_eq.1]; exact hmfn_l3, by rw [hloc5]; exact hloc3_fr4⟩
      · iexact H
    ihave #Hlp3_5 := hlp3_5_ent $$ Hinfo3
    -- [5] (*_1).f0 := Move(_3)
    have hcur5 : st5.th.curFrame = .ret fr5 := by rw [hst5_th, Thread.curFrame_append_singleton]
    iapply (borrows_step_move_local_to_borrowMutField hFuel hSemWf hbundle rfl rfl hsem1 hI0
      hres0_inst hres9_inst hres10_inst htup hwf9 hlay0 hlay9_sz (by rw [hpt9]) hsz9_inb hr9_fr hct9 hfree hnsp
      3 0 (.inl rfl) rfl hoff0_le fr5 hcur5 id3 ba3 id1 p1.addr ℓ p_target hal9_target hbaT_inb hbaT_pos
      hal_tupT (v0 := v0) (v1 := v1) (vi := v0) (v_src := v1) rfl hv0_ok hv1_ok hv0_ok hv1_ok hpts_sz0)
      $$ Hlp1_5 Hlp3_5 Hinfo1 Haddr Hinb9 Hown3_v1 Hown1
    iintro Hown3_bot Hown1 %st6 %hst6
    irevert Hown1; simp only [↓reduceIte]; iintro Hown1
    rcases borrows_sameRuntime_frame hst6 hst5_th with ⟨fr6, hst6_th, hfn6, hloc6⟩
    have hlp3_6_ent : alloc_info (T := X86_64) id3 .Stack ba3 sz0' al0' ⊢@{IProp GF}
        localPlace X86_64 fr6 3 id3 ba3 rty0.ty sz0' al0' := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn6, hfn5, hfn4]; exact hmfn_l3, by rw [hloc6, hloc5]; exact hloc3_fr4⟩
      · iexact H
    ihave #Hlp3_6 := hlp3_6_ent $$ Hinfo3
    -- [6] StorageDead 3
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
      rw [hfr_sd3_eq, hloc6, hloc5, hloc4_ins, hfr_sl3_eq, hloc3] at hrem3
      rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr2.locals ⟨mkName 3⟩ _ hget3_none2] at hrem3
      injection hrem3 with _ heq; exact heq.symm
    have hloc1_7 : fr7.locals.get ⟨mkName 1⟩ = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hloc7, hlocs7_eq]; exact hloc1_2
    have hloc2_7 : fr7.locals.get ⟨mkName 2⟩ = some { addr := ba2, provenance := some (id2, ()) } := by
      rw [hloc7, hlocs7_eq]; exact hloc2_fr2
    have hloc0_7 : fr7.locals.get ⟨mkName 0⟩ = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [hloc7, hlocs7_eq]; exact hloc0_2
    have hget4_none7 : fr7.locals.get ⟨mkName 4⟩ = none := by
      rw [hloc7, hlocs7_eq]; exact hget4_none2
    -- [7] StorageLive 4
    iapply (last_storageLive_fresh' (by rw [hctx_argc]; decide) (by rw [hctx_locs]; decide) hres0_inst hlay0' hwf0)
    iintro %fr_sl4 %⟨hst_sl4, _, _⟩
    have hfr_sl4_eq : fr_sl4 = fr7 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl4.symm.trans hst7_th)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    isplitr; · ipureintro; rw [hfr_sl4_eq]; exact hget4_none7
    iintro %id4 %ba4 %fr8 %st8 %⟨_, _, _, _, hfn8, hloc8_ins, hother8, hst8_th⟩ #Hlp4 Hown4
    irevert Hlp4; rw [hr0_eq.1]; iintro #Hlp4
    have hloc1_8 : fr8.locals.get ⟨mkName 1⟩ = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hother8 ⟨mkName 1⟩ (by decide), hfr_sl4_eq]; exact hloc1_7
    have hloc2_8 : fr8.locals.get ⟨mkName 2⟩ = some { addr := ba2, provenance := some (id2, ()) } := by
      rw [hother8 ⟨mkName 2⟩ (by decide), hfr_sl4_eq]; exact hloc2_7
    have hloc0_8 : fr8.locals.get ⟨mkName 0⟩ = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [hother8 ⟨mkName 0⟩ (by decide), hfr_sl4_eq]; exact hloc0_7
    have hlp2_8_ent : alloc_info (T := X86_64) id2 .Stack ba2 sz0' al0' ⊢@{IProp GF}
        localPlace X86_64 fr8 2 id2 ba2 I.resolvedTy.ty sz0' al0' := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn8, ← hfn2]; exact hfty2_fr2, hloc2_8⟩
      · iexact H
    ihave #Hlp2_8 := hlp2_8_ent $$ Hinfo2
    ihave #Hlp4_cp := Hlp4
    iunfold localPlace at Hlp4_cp
    icases Hlp4_cp with ⟨⟨_, %hloc4_fr8⟩, #Hinfo4⟩
    -- [8] _4 := Copy(_2)
    have hcur8 : st8.th.curFrame = .ret fr8 := by rw [hst8_th, Thread.curFrame_append_singleton]
    iapply (borrows_step_copy_var0_to_local hFuel hSemWf hbundle rfl rfl hI0 hCopyI hres0_inst hlay0 hpts_sz0
      hfree hnsp 4 2 fr8 hcur8 id4 ba4 id2 ba2 hv0_ok)
      $$ Hlp2_8 Hlp4 Hinfo4 Hown2_v0 Hown4
    iintro Hown2_v0 Hown4_v0 %st9 %hst9
    rcases borrows_sameRuntime_frame hst9 hst8_th with ⟨fr9, hst9_th, hfn9, hloc9⟩
    have hlp1_9_ent : alloc_info (T := X86_64) id1 .Stack p1.addr sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr9 1 id1 p1.addr rty10.ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn9, hfn8]; exact hmfn_l1, by rw [hloc9]; exact hloc1_8⟩
      · iexact H
    ihave #Hlp1_9 := hlp1_9_ent $$ Hinfo1
    have hlp4_9_ent : alloc_info (T := X86_64) id4 .Stack ba4 sz0' al0' ⊢@{IProp GF}
        localPlace X86_64 fr9 4 id4 ba4 I.resolvedTy.ty sz0' al0' := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn9, hfn8, ← hr0_eq.1]; exact hmfn_l4,
          by rw [hloc9]; exact hloc4_fr8⟩
      · iexact H
    ihave #Hlp4_9 := hlp4_9_ent $$ Hinfo4
    -- [9] (*_1).f1 := Move(_4)
    have hcur9 : st9.th.curFrame = .ret fr9 := by rw [hst9_th, Thread.curFrame_append_singleton]
    iapply (borrows_step_move_local_to_borrowMutField hFuel hSemWf hbundle rfl rfl hsem1 hI0
      hres0_inst hres9_inst hres10_inst htup hwf9 hlay0 hlay9_sz (by rw [hpt9]) hsz9_inb hr9_fr hct9 hfree hnsp
      4 1 (.inr rfl) rfl hoff1_le fr9 hcur9 id4 ba4 id1 p1.addr ℓ p_target hal9_target hbaT_inb hbaT_pos
      hal_tupT (v0 := v1) (v1 := v1) (vi := v1) (v_src := v0) rfl hv1_ok hv1_ok hv1_ok hv0_ok hpts_sz0)
      $$ Hlp1_9 Hlp4_9 Hinfo1 Haddr Hinb9 Hown4_v0 Hown1
    iintro Hown4_bot Hown1 %st10 %hst10
    irevert Hown1; simp only [show (1 : Nat) = 0 ↔ False from by decide, ↓reduceIte]; iintro Hown1
    rcases borrows_sameRuntime_frame hst10 hst9_th with ⟨fr10, hst10_th, hfn10, hloc10⟩
    have hlp4_10_ent : alloc_info (T := X86_64) id4 .Stack ba4 sz0' al0' ⊢@{IProp GF}
        localPlace X86_64 fr10 4 id4 ba4 rty0.ty sz0' al0' := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn10, hfn9, hfn8]; exact hmfn_l4,
          by rw [hloc10, hloc9]; exact hloc4_fr8⟩
      · iexact H
    ihave #Hlp4_10 := hlp4_10_ent $$ Hinfo4
    -- [10] StorageDead 4
    iapply (last_storageDead_uninit' (by rw [hctx_argc]; decide) (by rw [hctx_locs]; decide) hres0_inst hlay0')
    iintro %fr_sd4 %⟨hst_sd4, _, _⟩
    have hfr_sd4_eq : fr_sd4 = fr10 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sd4.symm.trans hst10_th)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    iexists id4, ba4
    isplitr; · rw [hfr_sd4_eq]; iexact Hlp4_10
    isplitl [Hown4_bot]; · iexact Hown4_bot
    iintro %locs11 %fr11 %st11 %⟨hrem4, _, _, _, hfn11, hloc11, hst11_th⟩
    have hlocs11_eq : locs11 = fr7.locals := by
      rw [hfr_sd4_eq, hloc10, hloc9, hloc8_ins, hfr_sl4_eq] at hrem4
      rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr7.locals ⟨mkName 4⟩ _ hget4_none7] at hrem4
      injection hrem4 with _ heq; exact heq.symm
    have hloc0_11 : fr11.locals.get ⟨mkName 0⟩ = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [hloc11, hlocs11_eq]; exact hloc0_7
    have hloc1_11 : fr11.locals.get ⟨mkName 1⟩ = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hloc11, hlocs11_eq]; exact hloc1_7
    have hloc2_11 : fr11.locals.get ⟨mkName 2⟩ = some { addr := ba2, provenance := some (id2, ()) } := by
      rw [hloc11, hlocs11_eq]; exact hloc2_7
    have hlp0_11_ent : alloc_info (T := X86_64) id0 .Stack ret_ptr.addr sz0 al0 ⊢@{IProp GF}
        localPlace X86_64 fr11 0 id0 ret_ptr.addr unitTy sz0 al0 := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn11]; exact hmfn_l0, hloc0_11⟩
      · iexact H
    ihave #Hlp0_11 := hlp0_11_ent $$ Hinfo0
    -- [11] _0 := Unit
    have hcur11 : st11.th.curFrame = .ret fr11 := by rw [hst11_th, Thread.curFrame_append_singleton]
    iapply (borrows_step_assign_unit_gen (ctx := ctx) hbundle hres_unit ⟨rfl, rfl⟩ 0 fr11 hcur11 id0 ret_ptr.addr sz0 al0)
      $$ Hlp0_11 Hun0
    iintro Hp0 %st12 %hst12
    rcases borrows_sameRuntime_frame hst12 hst11_th with ⟨fr12, hst12_th, hfn12, hloc12⟩
    have hlp2_12_ent : alloc_info (T := X86_64) id2 .Stack ba2 sz0' al0' ⊢@{IProp GF}
        localPlace X86_64 fr12 2 id2 ba2 rty0.ty sz0' al0' := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn12, hfn11]; exact hmfn_l2,
          by rw [hloc12]; exact hloc2_11⟩
      · iexact H
    ihave #Hlp2_12 := hlp2_12_ent $$ Hinfo2
    -- [12] StorageDead 2
    iapply (last_storageDead_deinit' (by rw [hctx_argc]; decide) (by rw [hctx_locs]; decide) hres0_inst hlay0')
    iintro %fr_sd2 %⟨hst_sd2, _, _⟩
    have hfr_sd2_eq : fr_sd2 = fr12 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sd2.symm.trans hst12_th)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    iexists id2, ba2, v0
    isplitr; · rw [hfr_sd2_eq]; iexact Hlp2_12
    isplitl [Hown2_v0]; · iexact Hown2_v0
    isplitr
    · have hres0_app : TyApp.resolve? X86_64 pc ctx.κ (TyApp.ofPoly ctx.κ 0) false 64 = .ok rty0 :=
        (TyApp.resolve?_ofPoly pc ctx.κ 0 false 64).trans hres0_inst
      have hiff0_sd := evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf ctx.κ (TyApp.traitRefsWf_ofPoly ctx.κ 0)
        (tyAppNoCycleStubs_ofPoly ctx.κ 0) hres0_app (by rw [hr0_eq.2, hpts_sz0]; rfl) ci.γt
        (stackPlace id2 ba2) v0 hv0_no hv0_bot hv0_uc (Or.inl (by rw [hr0_eq.2]; exact hfree))
      iintro Hown_pl
      iunfold ownValPlace at Hown_pl
      icases hiff0_sd.mp $$ Hown_pl with ⟨%mv_sd, Hpts_sd, _, _⟩
      iapply live_place_pts_to_uninit
      iexact Hpts_sd
    iintro %locs13 %fr13 %st13 %⟨hrem2, _, _, _, hfn13, hloc13, hst13_th⟩
    have hlocs13_eq : locs13 = fr0.locals := by
      rw [hfr_sd2_eq, hloc12, hloc11, hlocs11_eq, hloc7, hlocs7_eq, hloc2_ins, hfr_sl2_eq] at hrem2
      rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr0.locals ⟨mkName 2⟩ _ hget2_none] at hrem2
      injection hrem2 with _ heq; exact heq.symm
    have hloc1_13 : fr13.locals.get ⟨mkName 1⟩ = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hloc13, hlocs13_eq]; exact hloc1_get
    have hlp1_13_ent : alloc_info (T := X86_64) id1 .Stack p1.addr sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr13 1 id1 p1.addr rty10.ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn13]; exact hmfn_l1, hloc1_13⟩
      · iexact H
    ihave #Hlp1_13 := hlp1_13_ent $$ Hinfo1
    -- [13] Detach &mut borrow from _1, close into Return
    iapply (last_lupd (ctx := ctx) (ci := ci) (F := ci.entryMask)
      (P := iprop(locOwn (GF := GF) ci.γf (.alloc id1) 10 .bot ∗
        loanMutTok ctx.κ ci.γt ℓ 9 (.tuple [v1, v0])))) $$ [Hown1]
    · iapply (reorg_detachMutBorrow_root ctx.κ ci.γt ci.γf hgp10) $$ Hown1
    iintro ⟨Hown1_bot, Hmut_tok⟩
    ihave Hown_p_out := loanMutTok_at_place ctx.κ ci.γt $$ Haddr Hmut_tok
    have hres9_app : TyApp.resolve? X86_64 pc ctx.κ (TyApp.ofPoly ctx.κ 9) false 64 = .ok rty9 :=
      (TyApp.resolve?_ofPoly pc ctx.κ 9 false 64).trans hres9_inst
    have hno21 : (LLBCVal.tuple [v1, v0]).hasOuterLoan = false := by simp [LLBCVal.hasOuterLoan, hv0_no, hv1_no]
    have hbot21 : (LLBCVal.tuple [v1, v0]).hasNoBot = true := by simp [LLBCVal.hasNoBot, hv0_bot, hv1_bot]
    have huc21 : (LLBCVal.tuple [v1, v0]).hasNoOuterUnsafeCell = true := by
      simp [LLBCVal.hasNoOuterUnsafeCell, hv0_uc, hv1_uc]
    have hiff9_out := evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf ctx.κ
      (TyApp.traitRefsWf_ofPoly ctx.κ 9) (tyAppNoCycleStubs_ofPoly ctx.κ 9)
      hres9_app (by rw [hpt9]; rfl) ci.γt p_target (.tuple [v1, v0]) hno21 hbot21 huc21 (Or.inl hr9_fr)
    irevert Hown_p_out; unfold ownValPlace; rw [hiff9_out.to_eq]
    iintro ⟨%mv_out, Hpts_out, Hc_out, Hna_out⟩
    iapply (last_lupd_to_local_slot_res fr13 1 id1 p1 rty10.ty sz8 al8 10 .bot
      hprov1 hlay10_sz) $$ Hlp1_13 Hown1_bot
    · iintro %rty_p1 %⟨hres_p1, _⟩ Hown1_pl
      have hr_eq : rty_p1 = rty10 := by
        change ctx.κ.resolvePoly? 10 false = .ok rty_p1 at hres_p1
        rw [hres10_inst] at hres_p1; cases hres_p1; rfl
      rw [hp1_eq, borrows_stackPlace_widen_eq]
      have hres10_app : TyApp.resolve? X86_64 pc ctx.κ (TyApp.ofPoly ctx.κ 10) false 64 = .ok rty10 :=
        (TyApp.resolve?_ofPoly pc ctx.κ 10 false 64).trans hres10_inst
      imodintro
      iunfold ownValPlace at Hown1_pl
      iapply (evalTyAppPreds_ownPlace_bot ctx.κ hres10_app ci.γt (stackPlace id1 p1.addr)
        (by rw [_hpt10_sz]; rfl)).mp
      iexact Hown1_pl
    iintro Hslot1
    have hfr13_last : st13.th.stack.getLast? = some fr13 := by
      rw [hst13_th]; exact List.getLast?_concat
    have hperm_ret' : fr13.locals.entries.Perm ((ctx.mfn.ret, ret_ptr) :: [(⟨mkName 1⟩, p1)]) := by
      rw [hloc13, hlocs13_eq, hmfn_ret]; exact hperm0
    have hret_ty_wf : ci.callee_ret_ty.Wf X86_64 pc.env.prog := by rw [hret_ty_eq]; exact hwf_unit
    have hret_ty_lay : ci.callee_ret_ty.layout? X86_64 = some (.Sized sz0 al0) := by
      rw [hret_ty_eq]; exact hlay_unit
    have hret_ty_nsp : ci.callee_ret_ty.hasNoSafePtrs = true := by
      rw [hret_ty_eq]; unfold unitTy Ty.hasNoSafePtrs Ty.hasNoSafePtrsFields; rfl
    iapply (last_return_entry (ctx := ctx) (ci := ci)
      (Post := (swapPairSpec pc sem κ Guard).Post ci.γt)
      fr13 hfr13_last ret_ptr unitValue id0 sz0 al0 [(⟨mkName 1⟩, p1)]
      hperm_ret' hprov0 hret_ty_lay hret_ty_wf hret_ty_nsp)
    isplitl [Htok0]; · iexact Htok0
    isplitl [Hp0]; · rw [hret_ty_eq, hret_eq, borrows_stackPlace_widen_eq]; iexact Hp0
    isplitl [Hslot1]
    · dsimp only [listSep]; isplitl [Hslot1]; · rw [hfn13]; iexact Hslot1
      itrivial
    isplitl [HtokRet]; · iexact HtokRet
    iunfold swapPairSpec; dsimp only
    iexists p_target, v0, v1, mv_out, rty9, sz9
    isplitr; · ipureintro; exact ⟨rfl, hres9⟩
    unfold concretizesPoly ownValNoAddr
    irevert Hc_out Hna_out; rw [show ctx.κ = κ from rfl]; iintro Hc_out Hna_out
    iframe Hpts_out Hinb9 Hc_out Hna_out Hguard
  · istart; itrivial

end SwapPairVerify

/-! ## Section 3: Non-`u64` Concrete `Pair<bool>` Instantiations (`oBool`, `swapPairByValBool_lfn_spec`, `swapPairBool_lfn_spec`) -/

section ConcreteSwapPairBool

def sz2 : Specr.Size := { raw := 2 }

def pairBoolTy : MiniRust.Ty :=
  .Tuple [({ raw := 0 }, .Bool), ({ raw := 1 }, .Bool)]
    { «end» := sz2, align := al0, packed_align := none } none

def pairBoolPointee : PointeeInfo :=
  { layout := .Sized sz2 al0, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }

def refMutPairBoolTy : MiniRust.Ty := .Ptr (.Ref .Mutable pairBoolPointee)

def pairBoolOracleEntry : OracleEntry :=
  { declId := 1
    name := "borrows::Pair"
    typeArgs := [.Bool]
    typeArgPointees := [boolResolvedTy.pointee]
    typeArgPointeeOnly := [false]
    typeArgNominalKeys := [.bool]
    constArgs := []
    traitRefs := []
    resolvedTraitArgs := [.Builtin 0 [] false, .NoopDestruct]
    monoTy := pairBoolTy
    pointeeInfo := some pairBoolPointee
    markerTraitsExact := true }

def oBool : LayoutOracle :=
  { entries := borrowsBundle.oracle.entries ++ [pairBoolOracleEntry] }

def borrowsBundleOBool : PolyBundle :=
  { borrowsBundle with oracle := oBool }

theorem oBool_oracleValid :
    OracleValid X86_64 borrowsMonoProg borrowsBundleOBool :=
  MiniRust.Poly.checkBundleOracle_sound X86_64 borrowsMonoProg borrowsBundleOBool (by cbv)

theorem oBool_polyTysWf :
    BundlePolyTysWf X86_64 borrowsMonoProg borrowsBundleOBool where
  target_wf := borrowsBundle_polyTysWf.target_wf
  int_wf := borrowsBundle_polyTysWf.int_wf
  dyn_trait_wf := borrowsBundle_polyTysWf.dyn_trait_wf
  vtable_ptr_wf := borrowsBundle_polyTysWf.vtable_ptr_wf
  adt_vtable_wf := borrowsBundle_polyTysWf.adt_vtable_wf
  pattern_wf := by
    intro base pat hmem
    have hno : borrowsBundleOBool.polyTypes.toList.all
        (fun p => match p with | .Pattern _ (some _) => false | _ => true) = true := by decide
    have hf := List.all_eq_true.mp hno (.Pattern base (some pat)) hmem
    cases hf

theorem oBool_noCycleStubs : OracleNoCycleStubs borrowsBundleOBool := by
  intro e he
  have hall : borrowsBundleOBool.oracle.entries.all (fun x => !x.isCycleStub && !x.isCycleScratch) = true := by decide
  rw [List.all_eq_true] at hall
  have h := hall e he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

private theorem oBool_fresh_getPolyTy0 :
    getPolyTy? borrowsBundleOBool.withFreshClosures 0 = .ok (.TypeVar 0 0) := by
  unfold getPolyTy?; simp [PolyBundle.withFreshClosures]; rfl

private theorem oBool_fresh_getPolyTy1 :
    getPolyTy? borrowsBundleOBool.withFreshClosures 1 = .ok (.TypeVar 0 1) := by
  unfold getPolyTy?; simp [PolyBundle.withFreshClosures]; rfl

private theorem oBool_typeVar_parents_irrel {b : PolyBundle} {id idx : Nat}
    (hg : getPolyTy? b id = .ok (.TypeVar 0 idx)) (eEnv : MonoEnv) :
    MiniRust.Poly.resolvePoly? X86_64 b eEnv id false 64 =
      MiniRust.Poly.resolvePoly? X86_64 b { eEnv with traitArgParents := [] } id false 64 := by
  unfold MiniRust.Poly.resolvePoly?
  rw [hg]
  dsimp only [bind, Except.bind, Pure.pure, Except.pure]

private theorem oBool_resolve_var0_elim {b : PolyBundle}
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
  rw [hget] at h; dsimp only at h
  cases hpo : r0.isPointeeOnly <;> simp [hpo, throw, throwThe, MonadExceptOf.throw] at h
  cases h; exact ⟨rfl, rfl⟩

private theorem oBool_rTys_len_of_compat {entry : OracleEntry} {declId : Nat}
    {rTys : List ResolvedTy} {mConsts : List Int} {rTraits : List ResolvedTraitRef}
    (h : entry.matchesKeyDestructCompat declId (rTys.map (·.ty)) mConsts
      (rTys.map (·.pointee)) rTraits (rTys.map (·.isPointeeOnly))
      (normNicheTrees (rTys.map (·.nicheTree)))
      (normDynAssocs (rTys.map (·.dynAssocs)))
      (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
      (rTys.map (·.dynAssocValKeys))
      (rTys.map (·.nominalKey))
      (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) = true) :
    rTys.length = entry.typeArgs.length := by
  unfold OracleEntry.matchesKeyDestructCompat at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1.1.1.1.1.1.1.1.1.2, List.length_map]

private theorem oBool_base_fresh_getPolyTy0 :
    getPolyTy? borrowsBundle.withFreshClosures 0 = .ok (.TypeVar 0 0) := by
  unfold getPolyTy?; simp [PolyBundle.withFreshClosures]; rfl

private theorem oBool_base_fresh_getPolyTy1 :
    getPolyTy? borrowsBundle.withFreshClosures 1 = .ok (.TypeVar 0 1) := by
  unfold getPolyTy?; simp [PolyBundle.withFreshClosures]; rfl

private theorem oBool_resolve_typeVar_eq {b₁ b₂ : PolyBundle} {id idx : Nat}
    (h₁ : getPolyTy? b₁ id = .ok (.TypeVar 0 idx))
    (h₂ : getPolyTy? b₂ id = .ok (.TypeVar 0 idx)) (env : MonoEnv) :
    MiniRust.Poly.resolvePoly? X86_64 b₁ env id false 64 =
      MiniRust.Poly.resolvePoly? X86_64 b₂ env id false 64 := by
  unfold MiniRust.Poly.resolvePoly?
  rw [h₁, h₂]
  dsimp only [bind, Except.bind, Pure.pure, Except.pure]

private theorem oBool_field_resolve_eq (env : MonoEnv) (fid : PolyTyId)
    (hfid : fid = 0 ∨ fid = 1) :
    MiniRust.Poly.resolvePoly? X86_64 borrowsBundleOBool.withFreshClosures env fid false 64 =
      MiniRust.Poly.resolvePoly? X86_64 borrowsBundle.withFreshClosures env fid false 64 ∧
    MiniRust.Poly.resolvePoly? X86_64 borrowsBundleOBool env fid false 64 =
      MiniRust.Poly.resolvePoly? X86_64 borrowsBundle env fid false 64 := by
  rcases hfid with rfl | rfl
  · exact ⟨oBool_resolve_typeVar_eq oBool_fresh_getPolyTy0 oBool_base_fresh_getPolyTy0 env,
      oBool_resolve_typeVar_eq (borrows_getPolyTy0 oBool) rfl env⟩
  · exact ⟨oBool_resolve_typeVar_eq oBool_fresh_getPolyTy1 oBool_base_fresh_getPolyTy1 env,
      oBool_resolve_typeVar_eq (show getPolyTy? borrowsBundleOBool 1 = .ok (.TypeVar 0 1) from rfl) rfl env⟩

theorem oBool_oracleExact :
    ∀ declId, OracleDeclExactNonLegacy X86_64 borrowsMonoProg borrowsBundleOBool declId := by
  intro declId adt hadt
  have hadt_base : findAdt? borrowsBundle declId = .ok adt := hadt
  obtain ⟨hcl, hent⟩ := borrowsBundle_oracleExact declId adt hadt_base
  refine ⟨hcl, ?_⟩
  intro entry hmem hdecl
  change entry ∈ borrowsBundle.oracle.entries ++ [pairBoolOracleEntry] at hmem
  rcases List.mem_append.mp hmem with hmem0 | hmem_bool
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hent entry hmem0 hdecl
    have hfid01_of : ∀ fid,
        (match adt.kind with
         | .Struct fs | .Union fs => fid ∈ fs
         | .Enum vs => ∃ vn vd fs, (vn, vd, fs) ∈ vs ∧ fid ∈ fs
         | .Opaque | .Alias _ => False) → fid = 0 ∨ fid = 1 := by
      intro fid hfid
      rcases declId with _ | _ | _ | _ | k
      · have : adt = borrowsBundle.adts[0] := by cases hadt_base; rfl
        subst this; cases hfid
      · have : adt = borrowsBundle.adts[1] := by cases hadt_base; rfl
        subst this; change fid ∈ [0, 0] at hfid
        rcases List.mem_cons.mp hfid with rfl | h; · exact Or.inl rfl
        exact Or.inl (List.mem_singleton.mp h)
      · have : adt = borrowsBundle.adts[2] := by cases hadt_base; rfl
        subst this; rcases hfid with ⟨vn, vd, fs, hmv, hmf⟩
        change (vn, vd, fs) ∈ [("Nothing", 0, []), ("Just", 1, [0])] at hmv
        rcases List.mem_cons.mp hmv with ⟨rfl, rfl, rfl⟩ | hmv; · cases hmf
        obtain ⟨rfl, rfl, rfl⟩ := List.mem_singleton.mp hmv
        exact Or.inl (List.mem_singleton.mp hmf)
      · have : adt = borrowsBundle.adts[3] := by cases hadt_base; rfl
        subst this; change fid ∈ [0, 1] at hfid
        rcases List.mem_cons.mp hfid with rfl | h; · exact Or.inl rfl
        exact Or.inr (List.mem_singleton.mp h)
      · exfalso
        unfold findAdt? at hadt_base
        have hadts : borrowsBundle.adts.toList =
            [ borrowsBundle.adts[0]'(by decide), borrowsBundle.adts[1]'(by decide),
              borrowsBundle.adts[2]'(by decide), borrowsBundle.adts[3]'(by decide) ] := rfl
        rw [← Array.find?_toList, hadts] at hadt_base
        simp only [List.find?] at hadt_base
        have h0 : ((borrowsBundle.adts[0]'(by decide)).id == k + 4) = false := beq_false_of_ne (by change 0 ≠ k + 4; omega)
        have h1' : ((borrowsBundle.adts[1]'(by decide)).id == k + 4) = false := beq_false_of_ne (by change 1 ≠ k + 4; omega)
        have h2' : ((borrowsBundle.adts[2]'(by decide)).id == k + 4) = false := beq_false_of_ne (by change 2 ≠ k + 4; omega)
        have h3' : ((borrowsBundle.adts[3]'(by decide)).id == k + 4) = false := beq_false_of_ne (by change 3 ≠ k + 4; omega)
        rw [h0, h1', h2', h3'] at hadt_base; cases hadt_base
    refine ⟨h1, h2, h3, ⟨h4.1, fun eEnv _ fid hfid => ?_⟩, h5, h6, ?_⟩
    · rcases hfid01_of fid hfid with rfl | rfl
      · exact oBool_typeVar_parents_irrel oBool_fresh_getPolyTy0 eEnv
      · exact oBool_typeVar_parents_irrel oBool_fresh_getPolyTy1 eEnv
    · intro rTys mConsts rTraits htrLen hnc hcompat rTys' entryEnv adtEnv fid r₁ r₂ hfid hr₁ hr₂
      have hfid01 := hfid01_of fid hfid
      rw [(oBool_field_resolve_eq entryEnv fid hfid01).1] at hr₁
      rw [(oBool_field_resolve_eq adtEnv fid hfid01).2] at hr₂
      exact h7 rTys mConsts rTraits htrLen hnc hcompat fid r₁ r₂ hfid hr₁ hr₂
  · have hent_eq : entry = pairBoolOracleEntry := List.mem_singleton.mp hmem_bool
    subst hent_eq
    have hdecl1 : declId = 1 := hdecl.symm
    subst hdecl1
    have hadt1 : adt = borrowsBundle.adts[1] := by cases hadt_base; rfl
    subst hadt1
    refine ⟨rfl, rfl, rfl, ⟨rfl, fun eEnv _ fid hfid => by
        change fid ∈ [0, 0] at hfid
        rcases List.mem_cons.mp hfid with rfl | h
        · exact oBool_typeVar_parents_irrel oBool_fresh_getPolyTy0 eEnv
        · rw [List.mem_singleton.mp h]; exact oBool_typeVar_parents_irrel oBool_fresh_getPolyTy0 eEnv⟩,
      ?_, ?_, ?_⟩
    · intro tr htr
      rcases List.mem_cons.mp htr with rfl | htr
      · unfold ResolvedTraitRefWf ResolvedTraitRefAll; intro p hp; cases hp
      · rcases List.mem_cons.mp htr with rfl | htr
        · unfold ResolvedTraitRefWf ResolvedTraitRefAll; trivial
        · cases htr
    · intro da hda; cases hda
    · intro rTys mConsts rTraits _ _ hcompat rTys' entryEnv adtEnv fid r₁ r₂ hfid hr₁ hr₂
      have hlen1 : rTys.length = 1 := (oBool_rTys_len_of_compat hcompat).trans rfl
      rcases rTys with _ | ⟨r0, _ | _⟩ <;> simp at hlen1
      have hfid0 : fid = 0 := by
        change fid ∈ [0, 0] at hfid
        rcases List.mem_cons.mp hfid with rfl | h
        · rfl
        · exact List.mem_singleton.mp h
      subst hfid0
      have hrtys' : ∃ r0', rTys' = [r0'] ∧ r0'.ty = r0.ty ∧ r0'.pointee = r0.pointee := ⟨_, rfl, rfl, rfl⟩
      rcases hrtys' with ⟨r0', hr0'eq, ht0', hp0'⟩
      have h_ent : entryEnv.tyArgs = [r0'] := hr0'eq
      obtain ⟨ht1, hp1⟩ := oBool_resolve_var0_elim oBool_fresh_getPolyTy0 h_ent hr₁
      obtain ⟨ht2, hp2⟩ := oBool_resolve_var0_elim (borrows_getPolyTy0 oBool) rfl hr₂
      exact ⟨ht1.trans (ht0'.trans ht2.symm), hp1.trans (hp0'.trans hp2.symm)⟩

/-- Concrete `ProgCtx X86_64` constructor witnessing that `pc.bundle = { borrowsBundle with oracle := oBool }`
    is satisfiable with all `ProgCtx` invariants discharged. -/
def mkBorrowsOBoolProgCtx (env : GlobalEnv (BasicMem X86_64)) (hprog : env.prog = borrowsMonoProg) :
    { pc : ProgCtx X86_64 // pc.bundle = { borrowsBundle with oracle := oBool } ∧ pc.env = env } :=
  ⟨mkProgCtx borrowsBundleOBool borrowsMonoProg env hprog
      oBool_oracleValid oBool_polyTysWf oBool_oracleExact oBool_noCycleStubs,
    rfl, rfl⟩

def swapPairByValBoolMonoEnv : MonoEnv :=
  { tyArgs := [boolResolvedTy]
    constArgs := []
    traitArgs := [.Builtin 0 [] false, .NoopDestruct] }

def swapPairBoolMonoEnv : MonoEnv :=
  { tyArgs := [boolResolvedTy]
    constArgs := []
    traitArgs := [.Builtin 0 [] false, .Impl 1 [] [] [], .NoopDestruct] }

def swapPairByValBoolMfn : Function :=
  let locs :=
    ((((SpecMap.empty.insert ⟨mkName 0⟩ pairBoolTy).2.insert ⟨mkName 1⟩ pairBoolTy).2.insert
      ⟨mkName 2⟩ .Bool).2.insert ⟨mkName 3⟩ .Bool).2
  let bb0 : BasicBlock :=
    { statements :=
        [ .Validate (.Local ⟨mkName 1⟩) true,
          .StorageLive ⟨mkName 2⟩,
          .Assign (.Local ⟨mkName 2⟩) (.Load (.Field (.Local ⟨mkName 1⟩) 1)),
          .StorageLive ⟨mkName 3⟩,
          .Assign (.Local ⟨mkName 3⟩) (.Load (.Field (.Local ⟨mkName 1⟩) 0)),
          .Assign (.Local ⟨mkName 0⟩) (.Tuple [.Load (.Local ⟨mkName 2⟩), .Load (.Local ⟨mkName 3⟩)] pairBoolTy),
          .StorageDead ⟨mkName 3⟩,
          .StorageDead ⟨mkName 2⟩ ]
      terminator := .Return
      kind := .Regular }
  { locals := locs
    args := [⟨mkName 1⟩]
    ret := ⟨mkName 0⟩
    calling_convention := .Rust
    blocks := (SpecMap.empty.insert ⟨mkName 0⟩ bb0).2
    start := ⟨mkName 0⟩
    implicit_writes := swapPairByValPf.implicitWrites }

def swapPairBoolMfn : Function :=
  let locs :=
    (((((SpecMap.empty.insert ⟨mkName 0⟩ unitTy).2.insert ⟨mkName 1⟩ refMutPairBoolTy).2.insert
      ⟨mkName 2⟩ .Bool).2.insert ⟨mkName 3⟩ .Bool).2.insert ⟨mkName 4⟩ .Bool).2
  let bb0 : BasicBlock :=
    { statements :=
        [ .Validate (.Local ⟨mkName 1⟩) true,
          .StorageLive ⟨mkName 2⟩,
          .Assign (.Local ⟨mkName 2⟩) (.Load (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) pairBoolTy) 0)),
          .StorageLive ⟨mkName 3⟩,
          .Assign (.Local ⟨mkName 3⟩) (.Load (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) pairBoolTy) 1)),
          .Assign (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) pairBoolTy) 0) (.Load (.Local ⟨mkName 3⟩)),
          .Validate (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) pairBoolTy) 0) false,
          .StorageDead ⟨mkName 3⟩,
          .StorageLive ⟨mkName 4⟩,
          .Assign (.Local ⟨mkName 4⟩) (.Load (.Local ⟨mkName 2⟩)),
          .Assign (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) pairBoolTy) 1) (.Load (.Local ⟨mkName 4⟩)),
          .Validate (.Field (.Deref (.Load (.Local ⟨mkName 1⟩)) pairBoolTy) 1) false,
          .StorageDead ⟨mkName 4⟩,
          .Assign (.Local ⟨mkName 0⟩) (.Tuple [] unitTy),
          .StorageDead ⟨mkName 2⟩ ]
      terminator := .Return
      kind := .Regular }
  { locals := locs
    args := [⟨mkName 1⟩]
    ret := ⟨mkName 0⟩
    calling_convention := .Rust
    blocks := (SpecMap.empty.insert ⟨mkName 0⟩ bb0).2
    start := ⟨mkName 0⟩
    implicit_writes := swapPairPf.implicitWrites }

theorem swapPairByValBool_standardFunInst (prog : Program) (tbl : MonoTables) :
    StandardFunInst X86_64 { borrowsBundle with oracle := oBool } prog tbl
      swapPairByValPf swapPairByValBoolMonoEnv swapPairByValBoolMfn :=
  checkStandardFunInst_sound X86_64 (cert := {}) (by cbv)

theorem swapPairBool_standardFunInst (prog : Program) (tbl : MonoTables) :
    StandardFunInst X86_64 { borrowsBundle with oracle := oBool } prog tbl
      swapPairPf swapPairBoolMonoEnv swapPairBoolMfn :=
  checkStandardFunInst_sound X86_64 (cert := {}) (by cbv)

private theorem isCopyInterp_semTyInterp_bool {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) :
    IsCopyInterp (semTyInterp_bool (GF := GF) pc) := by
  intro γt v
  dsimp only [semTyInterp_bool, mkPrimSemTyInterp]
  iintro %h
  isplitr <;> ipureintro <;> exact h

private theorem borrows_pair_concretizes_elim {hlc : HasLC} {GF : BundledGFunctors}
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
    (v0 v1 : LLBCVal) (mv : MrValue) :
    concretizesPoly κ id (.tuple [v0, v1]) mv ⊢@{IProp GF}
      ∃ mv0 mv1, ⌜mv = .Tuple [mv0, mv1]⌝ ∗ I.concretizes v0 mv0 ∗ I.concretizes v1 mv1 := by
  have hadt : findAdt? pc.bundle 1 = .ok borrowsPairAdtDecl := by rw [hbundle]; exact borrows_adt1_find o
  have hresP_app : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ id) false 64 = .ok rtyPair :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hresP
  have hrl0 := resolveList?_ofPoly_base κ (T := X86_64) (pc := pc) 64
  have htrs0 := resolveTraitArgs?_ofPoly_clause κ (T := X86_64) (pc := pc)
  have hct' : resolveConstsAndTraitsLocal X86_64 pc.bundle
      { tyArgs := κ.tyArgs.map (·.resolvedTy), constArgs := κ.constArgs,
        traitArgs := κ.traitArgs.map (·.resolvedRef) } [] trIds 63 = .ok ([], rTraits') := hct
  have ⟨_, _, _, hf_conc, _⟩ := borrows_pair_fieldApp_eq κ hbundle hI0 hres0 hct
  have hsub_any : ∀ (a : PolyAdtDecl),
      mkAdtSubApps pc.bundle a [0] ((List.range κ.tyArgs.length).map TyApp.base)
        κ.constArgs ((List.range κ.traitArgs.length).map TraitArg.clause) =
      [TyApp.polyNoTrees 0 ((List.range κ.tyArgs.length).map TyApp.base)
        κ.constArgs ((List.range κ.traitArgs.length).map TraitArg.clause)] := by
    intro a
    have hpo_f : pc.bundle.hasPointeeOnly = false := by rw [hbundle]; rfl
    simp only [mkAdtSubApps, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      hpo_f, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, TyApp.polyWith]
  rw [hsub_any] at hf_conc
  have hmv_unfold : ∀ mv0 mv1 : MrValue,
      concretizesPoly κ id (.tuple [v0, v1]) (.Tuple [mv0, mv1]) =
        iprop(⌜True ∧ True⌝ ∗
          ((I.concretizes v0 mv0 ∗ (I.concretizes v1 mv1 ∗ emp)) ∗
            val_valid X86_64 pc.env (.Tuple [mv0, mv1]) rtyPair.ty)) := by
    intro mv0 mv1
    unfold concretizesPoly TyApp.ofPoly
    dsimp only [TyApp.ofPoly] at hresP_app
    rw [concretizesApp_poly]; unfold concretizesPolyApp
    simp only [TyApp.polyWith_true, hresP_app, hrl0, htrs0, hgp, hadt, hct', hsem1,
      borrows_adt1_notBox, borrows_adt1_notUC, borrows_adt1_fields, htup,
      Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil]
    have hnil : concretizesList κ 64 [] [] [] = iprop(emp) := by rw [concretizesList.eq_def]
    rw [concretizesList.eq_2, concretizesList.eq_2, hnil, hsub_any]
    rw [hf_conc 64 v0 mv0 (by omega), hf_conc 64 v1 mv1 (by omega)]
  have hmv_ne : ∀ mvs : List MrValue, mvs.length ≠ 2 →
      concretizesPoly κ id (.tuple [v0, v1]) (.Tuple mvs) ⊢@{IProp GF} ⌜False⌝ := by
    intro mvs hne
    unfold concretizesPoly TyApp.ofPoly
    dsimp only [TyApp.ofPoly] at hresP_app
    rw [concretizesApp_poly]; unfold concretizesPolyApp
    simp only [TyApp.polyWith_true, hresP_app, hrl0, htrs0, hgp, hadt, hct', hsem1,
      borrows_adt1_notBox, borrows_adt1_notUC, borrows_adt1_fields, htup,
      Bool.false_eq_true, ↓reduceIte]
    iintro ⟨%⟨_, hlen⟩, _⟩
    ipureintro; exact hne hlen
  have hmv_other : ∀ mv_o : MrValue, (∀ mvs, mv_o ≠ .Tuple mvs) →
      concretizesPoly κ id (.tuple [v0, v1]) mv_o = iprop(⌜False⌝) := by
    intro mv_o hno
    unfold concretizesPoly TyApp.ofPoly
    dsimp only [TyApp.ofPoly] at hresP_app
    rw [concretizesApp_poly]; unfold concretizesPolyApp
    simp only [TyApp.polyWith_true, hresP_app, hrl0, htrs0, hgp, hadt, hct', hsem1,
      borrows_adt1_notBox, borrows_adt1_notUC, borrows_adt1_fields, htup,
      Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
    cases mv_o with
    | Tuple mvs => exact (hno mvs rfl).elim
    | _ => rfl
  cases mv with
  | Tuple mvs =>
    cases mvs with
    | cons mv0 rest =>
      cases rest with
      | cons mv1 rest' =>
        cases rest' with
        | nil =>
          rw [hmv_unfold mv0 mv1]
          iintro ⟨_, ⟨Hc0, Hc1, _⟩, _⟩
          iexists mv0, mv1
          isplitr; · ipureintro; rfl
          iframe Hc0 Hc1
        | cons _ _ => iintro Hc; icases hmv_ne _ (by simp) $$ Hc with %hf; exact False.elim hf
      | nil => iintro Hc; icases hmv_ne _ (by simp) $$ Hc with %hf; exact False.elim hf
    | nil => iintro Hc; icases hmv_ne _ (by simp) $$ Hc with %hf; exact False.elim hf
  | _ =>
    rw [hmv_other _ (fun _ h => by cases h)]
    iintro %hf; exact False.elim hf

private theorem oBool_resolvePoly_8 :
    ∃ rty8, MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := oBool }
      swapPairByValBoolMonoEnv 8 false 64 = .ok rty8 ∧
      rty8.ty = pairBoolTy ∧ rty8.pointee = pairBoolPointee := by
  have hty : (MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := oBool }
      swapPairByValBoolMonoEnv 8 false 64).map (·.ty) = .ok pairBoolTy := by cbv
  have hpt : (MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := oBool }
      swapPairByValBoolMonoEnv 8 false 64).map (·.pointee) = .ok pairBoolPointee := by cbv
  generalize MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := oBool }
      swapPairByValBoolMonoEnv 8 false 64 = res at hty hpt ⊢
  cases res with
  | error _ => cases hty
  | ok r => exact ⟨r, rfl, Except.ok.inj hty, Except.ok.inj hpt⟩

private theorem oBool_resolvePoly_9 :
    ∃ rty9, MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := oBool }
      swapPairBoolMonoEnv 9 false 64 = .ok rty9 ∧
      rty9.ty = pairBoolTy ∧ rty9.pointee = pairBoolPointee := by
  have hty : (MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := oBool }
      swapPairBoolMonoEnv 9 false 64).map (·.ty) = .ok pairBoolTy := by cbv
  have hpt : (MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := oBool }
      swapPairBoolMonoEnv 9 false 64).map (·.pointee) = .ok pairBoolPointee := by cbv
  generalize MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := oBool }
      swapPairBoolMonoEnv 9 false 64 = res at hty hpt ⊢
  cases res with
  | error _ => cases hty
  | ok r => exact ⟨r, rfl, Except.ok.inj hty, Except.ok.inj hpt⟩

private theorem oBool_resolvePoly_10 :
    ∃ rty10, MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := oBool }
      swapPairBoolMonoEnv 10 false 64 = .ok rty10 ∧
      rty10.ty = refMutPairBoolTy := by
  have hty : (MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := oBool }
      swapPairBoolMonoEnv 10 false 64).map (·.ty) = .ok refMutPairBoolTy := by cbv
  generalize MiniRust.Poly.resolvePoly? X86_64 { borrowsBundle with oracle := oBool }
      swapPairBoolMonoEnv 10 false 64 = res at hty ⊢
  cases res with
  | error _ => cases hty
  | ok r => exact ⟨r, rfl, Except.ok.inj hty⟩

private theorem oBool_val_valid_pairBool {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (b0 b1 : Bool) :
    ⊢@{IProp GF} val_valid X86_64 env (.Tuple [.Bool b0, .Bool b1]) pairBoolTy := by
  unfold pairBoolTy
  rw [val_valid.eq_def]
  simp only [tuple_fields_valid]
  isplitr; · ipureintro; rfl
  isplitr; · unfold val_valid; itrivial
  isplitr; · unfold val_valid; itrivial
  itrivial

def swapPairByValBoolSpec {GF : BundledGFunctors} (b0 b1 : Bool) : LFnSpec GF :=
  { Pre := fun _ args => iprop(⌜args = [(.Tuple [.Bool b0, .Bool b1], pairBoolTy)]⌝)
    Post := fun _ rv => iprop(⌜rv = .Tuple [.Bool b1, .Bool b0]⌝) }

/-- Concrete non-`u64` (`T = bool`, `I = semTyInterp_bool pc`) instantiation of polymorphic
    `swapPairByVal_lfn_spec` under extended oracle `oBool`, proving non-vacuity for `T ≠ u64`. -/
theorem swapPairByValBool_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64)
    (hbundle : pc.bundle = { borrowsBundle with oracle := oBool })
    (TermPost : TerminationInfo → IProp GF)
    (b0 b1 : Bool) :
    ⊢@{IProp GF} lfn_spec pc TermPost swapPairByValBoolMfn (swapPairByValBoolSpec b0 b1) := by
  let sem : SemCtx X86_64 GF pc := SemCtx.empty
  let I_bool : SemTyInterp X86_64 GF pc := semTyInterp_bool pc
  let tr0 : TraitClauseSpec X86_64 GF pc :=
    TraitClauseSpec.ofRef (.Builtin 0 [] false)
      (by simp [LLBC.Poly.ResolvedTraitRefWf, LLBC.Poly.ResolvedTraitRefAll])
      (by simp [LLBC.Poly.TraitRefAllTy])
  let tr1 : TraitClauseSpec X86_64 GF pc := TraitClauseSpec.noopDestruct
  let κ_bool : InstCtx X86_64 GF pc sem :=
    { tyArgs := [I_bool], constArgs := [], traitArgs := [tr0, tr1] }
  have hFuel : BundleFuelStable X86_64 pc.bundle :=
    hbundle ▸ borrowsBundle_fuelStable oBool
  have hmono : κ_bool.monoEnv = swapPairByValBoolMonoEnv := rfl
  have hI0 : κ_bool.tyArgs[0]? = some I_bool := rfl
  have hstd : StandardFunInst X86_64 pc.bundle pc.env.prog borrowsTbl swapPairByValPf κ_bool.monoEnv swapPairByValBoolMfn := by
    rw [hbundle, hmono]
    exact swapPairByValBool_standardFunInst pc.env.prog borrowsTbl
  have hgp8 : getPolyTy? pc.bundle 8 = .ok (.Adt 1 [0] [] [5, 6]) := by
    rw [hbundle]; rfl
  have hres0_bool : κ_bool.resolvePoly? 0 false = .ok boolResolvedTy := by
    change MiniRust.Poly.resolvePoly? X86_64 pc.bundle swapPairByValBoolMonoEnv 0 false 64 = .ok boolResolvedTy
    rw [hbundle]; rfl
  obtain ⟨rty8, hres8_raw, hrty8_ty, _⟩ := oBool_resolvePoly_8
  have hres8_bool : κ_bool.resolvePoly? 8 false = .ok rty8 := by
    change MiniRust.Poly.resolvePoly? X86_64 pc.bundle swapPairByValBoolMonoEnv 8 false 64 = .ok rty8
    rw [hbundle]; exact hres8_raw
  have htup8 : rty8.ty = .Tuple [({ raw := 0 }, I_bool.resolvedTy.ty), ({ raw := 1 }, I_bool.resolvedTy.ty)]
      { «end» := sz2, align := al0, packed_align := none } none :=
    hrty8_ty
  have hct8 : resolveConstsAndTraitsLocal X86_64 pc.bundle κ_bool.monoEnv [] [5, 6] 63 =
      .ok ([], [.Builtin 0 [] false, .NoopDestruct]) := by
    rw [hbundle, hmono]; cbv
  let Guard : LLBCVal → LLBCVal → IProp GF := fun v0 v1 =>
    iprop(⌜v0 = .bool b0 ∧ v1 = .bool b1⌝)
  have hspec_poly : ⊢@{IProp GF} lfn_spec pc TermPost swapPairByValBoolMfn (swapPairByValSpec pc sem κ_bool Guard) := by
    unfold lfn_spec
    imodintro
    exact swapPairByVal_lfn_spec pc sem hFuel SemCtxOwnValWf.empty hbundle rfl κ_bool
      hI0 rfl rfl borrows_bool_noSafePtrs hstd TermPost Guard
  istart
  iapply (lfn_spec_mono pc TermPost swapPairByValBoolMfn
    (swapPairByValSpec pc sem κ_bool Guard) (swapPairByValBoolSpec b0 b1))
  · iintro %γt %args Hpre
    iunfold swapPairByValBoolSpec at Hpre
    icases Hpre with %hargs
    iunfold swapPairByValSpec
    iexists (.bool b0), (.bool b1), (.Tuple [.Bool b0, .Bool b1]), rty8
    isplitr
    · ipureintro
      refine ⟨hres8_bool, ?_, (fun h => by cases h), (fun h => by cases h),
        rfl, rfl, rfl, rfl, by simp [LLBCVal.hasNoOuterUnsafeCell], by simp [LLBCVal.hasNoOuterUnsafeCell]⟩
      rw [hargs, hrty8_ty]
    isplitr
    · iapply (borrows_pair_concretizes_intro κ_bool hbundle rfl hgp8 hI0 hres0_bool hres8_bool htup8 hct8
        (.bool b0) (.bool b1) (.Bool b0) (.Bool b1))
      · rw [borrows_var0_concretizes κ_bool hbundle hI0 hres0_bool]
        dsimp only [I_bool, semTyInterp_bool, mkPrimSemTyInterp]
        ipureintro; exact ⟨b0, rfl, rfl⟩
      · rw [borrows_var0_concretizes κ_bool hbundle hI0 hres0_bool]
        dsimp only [I_bool, semTyInterp_bool, mkPrimSemTyInterp]
        ipureintro; exact ⟨b1, rfl, rfl⟩
      · rw [hrty8_ty]; iapply (oBool_val_valid_pairBool pc.env b0 b1)
    isplitr
    · iapply (borrows_pair_ownNoAddr_intro κ_bool hbundle rfl hgp8 hI0 hres0_bool hres8_bool htup8 hct8
        γt (fun h => by cases h) rfl (fun h => by cases h) rfl)
      · dsimp only [I_bool, semTyInterp_bool, mkPrimSemTyInterp]
        ipureintro; exact ⟨.Bool b0, b0, rfl, rfl⟩
      · dsimp only [I_bool, semTyInterp_bool, mkPrimSemTyInterp]
        ipureintro; exact ⟨.Bool b1, b1, rfl, rfl⟩
    · ipureintro; exact ⟨rfl, rfl⟩
  · iintro %γt %rv Hpost
    iunfold swapPairByValSpec at Hpost
    icases Hpost with ⟨%v0', %v1', Hconc', _, %⟨hv0_eq, hv1_eq⟩⟩
    subst hv0_eq hv1_eq
    icases borrows_pair_concretizes_elim κ_bool hbundle rfl hgp8 hI0 hres0_bool hres8_bool htup8 hct8
      (.bool b1) (.bool b0) rv $$ Hconc' with ⟨%mv0, %mv1, %hrv_eq, Hconc0, Hconc1⟩
    irevert Hconc0 Hconc1
    dsimp only [I_bool, semTyInterp_bool, mkPrimSemTyInterp]
    iintro %hc0 %hc1
    rcases hc0 with ⟨b1', hb1_eq, hmv0_eq⟩
    rcases hc1 with ⟨b0', hb0_eq, hmv1_eq⟩
    injection hb1_eq with hb1'; injection hb0_eq with hb0'
    subst hb1' hb0' hmv0_eq hmv1_eq
    iunfold swapPairByValBoolSpec
    ipureintro; exact hrv_eq
  · iapply hspec_poly

def swapPairBoolSpec {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (pc : ProgCtx X86_64) (p_target : MrPlace) (b0 b1 : Bool) : LFnSpec GF :=
  { Pre := fun _ args => iprop(
      ⌜args = [(.Ptr p_target.ptr, refMutPairBoolTy)] ∧
        p_target.aligned = true ∧ p_target.ptr.metadata = none ∧
        al0.isAligned p_target.ptr.thin_pointer.addr = true ∧
        SpecInt.inBounds (p_target.ptr.thin_pointer.addr + sz2.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
        0 < p_target.ptr.thin_pointer.addr⌝ ∗
      live_place_pts X86_64 pc.env p_target (.own 1) (.Tuple [.Bool b0, .Bool b1]) pairBoolTy ∗
      live_place_inbounds X86_64 p_target sz2)
    Post := fun _ rv => iprop(
      ⌜rv = unitValue⌝ ∗
      live_place_pts X86_64 pc.env p_target (.own 1) (.Tuple [.Bool b1, .Bool b0]) pairBoolTy ∗
      live_place_inbounds X86_64 p_target sz2) }

/-- Concrete non-`u64` (`T = bool`, `I = semTyInterp_bool pc`) instantiation of polymorphic
    `swapPair_lfn_spec` under extended oracle `oBool`, proving non-vacuity for `T ≠ u64`. -/
theorem swapPairBool_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64)
    (hbundle : pc.bundle = { borrowsBundle with oracle := oBool })
    (TermPost : TerminationInfo → IProp GF)
    (p_target : MrPlace) (b0 b1 : Bool) :
    ⊢@{IProp GF} lfn_spec pc TermPost swapPairBoolMfn (swapPairBoolSpec pc p_target b0 b1) := by
  let sem : SemCtx X86_64 GF pc := SemCtx.empty
  let I_bool : SemTyInterp X86_64 GF pc := semTyInterp_bool pc
  let tr0 : TraitClauseSpec X86_64 GF pc :=
    TraitClauseSpec.ofRef (.Builtin 0 [] false)
      (by simp [LLBC.Poly.ResolvedTraitRefWf, LLBC.Poly.ResolvedTraitRefAll])
      (by simp [LLBC.Poly.TraitRefAllTy])
  let tr1 : TraitClauseSpec X86_64 GF pc :=
    TraitClauseSpec.ofRef (.Impl 1 [] [] [])
      (by simp [LLBC.Poly.ResolvedTraitRefWf, LLBC.Poly.ResolvedTraitRefAll])
      (by simp [LLBC.Poly.TraitRefAllTy])
  let tr2 : TraitClauseSpec X86_64 GF pc := TraitClauseSpec.noopDestruct
  let κ_bool : InstCtx X86_64 GF pc sem :=
    { tyArgs := [I_bool], constArgs := [], traitArgs := [tr0, tr1, tr2] }
  have hFuel : BundleFuelStable X86_64 pc.bundle :=
    hbundle ▸ borrowsBundle_fuelStable oBool
  have hmono : κ_bool.monoEnv = swapPairBoolMonoEnv := rfl
  have hres_unit : resolvePolyTy? X86_64 pc.bundle κ_bool.monoEnv 3 = .ok unitTy := by
    rw [hbundle, hmono]; rfl
  have hI0 : κ_bool.tyArgs[0]? = some I_bool := rfl
  have hstd : StandardFunInst X86_64 pc.bundle pc.env.prog borrowsTbl swapPairPf κ_bool.monoEnv swapPairBoolMfn := by
    rw [hbundle, hmono]
    exact swapPairBool_standardFunInst pc.env.prog borrowsTbl
  have hgp9 : getPolyTy? pc.bundle 9 = .ok (.Adt 1 [0] [] [5, 7]) := by
    rw [hbundle]; exact borrows_getPolyTy9 oBool
  have hres0_bool : κ_bool.resolvePoly? 0 false = .ok boolResolvedTy := by
    change MiniRust.Poly.resolvePoly? X86_64 pc.bundle swapPairBoolMonoEnv 0 false 64 = .ok boolResolvedTy
    rw [hbundle]; rfl
  obtain ⟨rty9, hres9_raw, hrty9_ty, hrty9_pt⟩ := oBool_resolvePoly_9
  have hres9_bool : κ_bool.resolvePoly? 9 false = .ok rty9 := by
    change MiniRust.Poly.resolvePoly? X86_64 pc.bundle swapPairBoolMonoEnv 9 false 64 = .ok rty9
    rw [hbundle]; exact hres9_raw
  obtain ⟨rty10, hres10_raw, hrty10_ty⟩ := oBool_resolvePoly_10
  have hres10_bool : κ_bool.resolvePoly? 10 false = .ok rty10 := by
    change MiniRust.Poly.resolvePoly? X86_64 pc.bundle swapPairBoolMonoEnv 10 false 64 = .ok rty10
    rw [hbundle]; exact hres10_raw
  have htup9 : rty9.ty = .Tuple [({ raw := 0 }, I_bool.resolvedTy.ty), ({ raw := 1 }, I_bool.resolvedTy.ty)]
      { «end» := sz2, align := al0, packed_align := none } none :=
    hrty9_ty
  have hct9 : resolveConstsAndTraitsLocal X86_64 pc.bundle κ_bool.monoEnv [] [5, 7] 63 =
      .ok ([], [.Builtin 0 [] false, .NoopDestruct]) := by
    rw [hbundle, hmono]; cbv
  let Guard : MrPlace → LLBCVal → LLBCVal → IProp GF := fun p v0 v1 => iprop(
    ⌜p = p_target ∧ v0 = .bool b0 ∧ v1 = .bool b1⌝ ∗
    live_place_inbounds X86_64 p_target sz2)
  have hspec_poly : ⊢@{IProp GF} lfn_spec pc TermPost swapPairBoolMfn (swapPairSpec pc sem κ_bool Guard) := by
    unfold lfn_spec
    imodintro
    exact swapPair_lfn_spec pc sem hFuel SemCtxOwnValWf.empty hbundle rfl κ_bool hres_unit
      hI0 (isCopyInterp_semTyInterp_bool pc) rfl rfl borrows_bool_noSafePtrs hstd TermPost Guard
  istart
  iapply (lfn_spec_mono pc TermPost swapPairBoolMfn
    (swapPairSpec pc sem κ_bool Guard) (swapPairBoolSpec pc p_target b0 b1))
  · iintro %γt %args Hpre
    iunfold swapPairBoolSpec at Hpre
    icases Hpre with ⟨%⟨hargs, hal_a, hal_m, hal_al, hinb, hpos⟩, Hpts, #Hinb⟩
    iunfold swapPairSpec
    iexists p_target, (.bool b0), (.bool b1), (.Tuple [.Bool b0, .Bool b1]), rty9, rty10, sz2, al0
    have hpt9_sz : rty9.pointee.layout = .Sized sz2 al0 := by rw [hrty9_pt]; rfl
    isplitr
    · ipureintro
      refine ⟨hres9_bool, hres10_bool, hpt9_sz, ?_, hal_a, hal_m, hal_al, hinb, hpos,
        (fun h => by cases h), (fun h => by cases h), rfl, rfl, rfl, rfl,
        by simp [LLBCVal.hasNoOuterUnsafeCell], by simp [LLBCVal.hasNoOuterUnsafeCell]⟩
      rw [hargs, hrty10_ty]
    isplitl [Hpts]; · rw [hrty9_ty]; iexact Hpts
    isplitr; · iexact Hinb
    isplitr
    · iapply (borrows_pair_concretizes_intro κ_bool hbundle rfl hgp9 hI0 hres0_bool hres9_bool htup9 hct9
        (.bool b0) (.bool b1) (.Bool b0) (.Bool b1))
      · rw [borrows_var0_concretizes κ_bool hbundle hI0 hres0_bool]
        dsimp only [I_bool, semTyInterp_bool, mkPrimSemTyInterp]
        ipureintro; exact ⟨b0, rfl, rfl⟩
      · rw [borrows_var0_concretizes κ_bool hbundle hI0 hres0_bool]
        dsimp only [I_bool, semTyInterp_bool, mkPrimSemTyInterp]
        ipureintro; exact ⟨b1, rfl, rfl⟩
      · rw [hrty9_ty]; iapply (oBool_val_valid_pairBool pc.env b0 b1)
    isplitr
    · iapply (borrows_pair_ownNoAddr_intro κ_bool hbundle rfl hgp9 hI0 hres0_bool hres9_bool htup9 hct9
        γt (fun h => by cases h) rfl (fun h => by cases h) rfl)
      · dsimp only [I_bool, semTyInterp_bool, mkPrimSemTyInterp]
        ipureintro; exact ⟨.Bool b0, b0, rfl, rfl⟩
      · dsimp only [I_bool, semTyInterp_bool, mkPrimSemTyInterp]
        ipureintro; exact ⟨.Bool b1, b1, rfl, rfl⟩
    · isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl⟩
      · iexact Hinb
  · iintro %γt %rv Hpost
    iunfold swapPairSpec at Hpost
    icases Hpost with ⟨%p', %v0', %v1', %mv', %rty9', %sz9', %⟨hrv, hres9'⟩, Hpts', _, Hconc', _, %⟨hp_eq, hv0_eq, hv1_eq⟩, #Hinb2⟩
    subst hp_eq hv0_eq hv1_eq
    have hr9'_eq : rty9' = rty9 := by rw [hres9_bool] at hres9'; cases hres9'; rfl
    icases borrows_pair_concretizes_elim κ_bool hbundle rfl hgp9 hI0 hres0_bool hres9_bool htup9 hct9
      (.bool b1) (.bool b0) mv' $$ Hconc' with ⟨%mv0, %mv1, %hmv_eq, Hconc0, Hconc1⟩
    irevert Hconc0 Hconc1
    dsimp only [I_bool, semTyInterp_bool, mkPrimSemTyInterp]
    iintro %hc0 %hc1
    rcases hc0 with ⟨b1', hb1_eq, hmv0_eq⟩
    rcases hc1 with ⟨b0', hb0_eq, hmv1_eq⟩
    injection hb1_eq with hb1'; injection hb0_eq with hb0'
    subst hb1' hb0' hmv0_eq hmv1_eq hmv_eq
    iunfold swapPairBoolSpec
    isplitr; · ipureintro; exact hrv
    rw [hr9'_eq, hrty9_ty]
    iframe Hpts' Hinb2
  · iapply hspec_poly

end ConcreteSwapPairBool

end LLBC.Showcases.BorrowsAndLoops
