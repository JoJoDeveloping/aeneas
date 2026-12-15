/-
  Wave-3C / Wave-3D Concrete `BodySoundLinkInputs` Instantiation
  (`Proofs.Aeneas.IrisWP.BodySoundInputsInst`, Milestone `M63a`).

  Provides concrete constructors and kernel-checked proofs for all non-leaf fields of
  `BodySoundLinker.BodySoundLinkInputs`:
  1. **Section 1 — Crate / Bundle Enum Alignment & `hrefId`**:
     - `checkEnumDeclAlign`, `checkBundleEnumBack`, `checkCrateBundleEnumsAlign`,
       `findLoweredPolyTyId?`, `findLoweredPolyTyId?_lowers`.
     - `mkHrefId_of_bundleEnumsAlign`, `tyLowers_adt_getPolyTy?`,
       `live_place_pts_variant_mem_rVariants`, `i128_carrier_and_bringInBounds`,
       `readTargetVal_variant_enum_inv`, `expandSymEnum_find_branch_inv`,
       `readTargetVal_of_symEnumHole`.
  2. **Section 2 — Computable Statement-Tree AST Well-Formedness (`hclosed`, `hbodyWf`,
     `hstmtToRval`, `hstmtToSwitchOp`)**:
     - `checkStmtBodyAstWf`, `checkStmtsBodyAstWf`, `checkBlockListBodyAstWf`,
       `checkFunBodyAstWf`, `mkStmtWfClosed`, `mkBodyStmtWf_of_check`,
       `mkStmtToRvalWf`, `mkStmtToSwitchOpWf`.
     - `checkAllCopySwitchesAreEnumsStmt` / `checkAllCopySwitchesAreEnumsFun` and
       `checkNoEnumCopySwitchesStmt` / `checkNoEnumCopySwitchesFun` + closed conjunctions
       `stmtBodyAstWfAllCopyEnums` and `stmtBodyAstWfNoEnumSwitches`.
  3. **Section 3 — `hdropArg`, `hrelStaticOk`, `hnbox_oracle`, & `DropLoweringAlignHyp`**:
     - `mkDropRootArgWf_none`, `mkDropRootArgWf_some`, `mkDropRootArgWf_of_entryInit`.
     - `mkStateRelStaticSideOk`, `mkStateRelStaticSideOk_mono`, `mkStateRelStaticSideOk_of_entryInit`.
     - `mkNotShallowBoxDropOfOracle_guarded` (for guarded `callOracle` tables) and
       `mkNotShallowBoxDropOfOracle_std` (`CompileCrateCore.mkCrateCalleeSpecTable`).
     - `noopDestructFnPtr_dropCalleeNeedsDrop_false`, `GlobalFnPtrsDomValid`,
       `checkPfAllDropsBuiltinNoop`, `mkDropLoweringAlignHyp_of_pfBuiltinNoop`,
       `mkDropLoweringAlignHyp_allNoopBundle`, `CrateDropSpecsAlign`, `mkDropLoweringAlignHyp`.
  4. **Section 4 — Enum Switch Place-Typing, Monomorphized Lowering, & Discriminant Focus
     (`hswitch_enum_m`, `hswitch_enum_ty`, `enumConcreteFocus`, `enumSymFocus`)**:
     - `checkRvalAstWf_discriminant_inv`, `resolveEnumFromDiscrProps`, `mkCharonSwitchEnumMHyp`.
     - `mkCharonSwitchEnumTyHyp_of_allCopyEnums`, `CharonSwitchEnumPlaceTyped`,
       `mkCharonSwitchEnumTyHyp`.
     - `mkEnumSwitchConcreteFocusHyp` (zero extra hooks),
       `CharonEnumSwitchSymInv`, `mkEnumSwitchSymFocusHyp`, `mkEnumSwitchSymFocusHyp_noEnumSwitches`.
  5. **Section 5 — Master `BodySoundLinkInputs` & `SymEvalStmtsSoundHyp` Assemblers**:
     - `mkBodySoundLinkInputs`, `mkBodySoundLinkInputs_allCopyEnums`,
       `mkBodySoundLinkInputs_noEnumSwitches`, `mkSymEvalStmtsSound_of_concreteInputs`.
  6. **Section 6 — Silent Kernel Sanity Canaries (`private noncomputable example`)**.
-/
import Proofs.Aeneas.IrisWP.BodySoundLinker
import Proofs.Aeneas.IrisWP.CharonStateOpsDropInst
import Proofs.Aeneas.Elab.CompileCrateCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open _root_.MiniRust.LLBC.Reg
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Crate / Bundle Enum Alignment & `hrefId` -/

section CrateBundleEnumAlign

/-- Computable alignment check for a single `TypeDecl` `id` (`[P2-B118-1]`): every `.Enum k_vs`
    in `krate` has `Nodup` discriminants fitting in signed `I128`, and whenever `id` is present in
    `bundle.adts` (unpruned), it lowers to a non-`Box` `.Enum b_vs` with matching discriminants. -/
def checkEnumDeclAlign (bundle : PolyBundle) (id : Nat) (td : MiniRust.LLBC.Reg.TypeDecl) : Bool :=
  match td.kind with
  | .Enum k_vs =>
    decide ((k_vs.map (·.discriminant.value)).Nodup) &&
    (k_vs.all fun vd => (_root_.Aeneas.Std.IScalar.ofInt? 64 .I128 vd.discriminant.value).isSome) &&
    match findAdt? bundle id with
    | .ok adt =>
      !adt.isBox &&
      match adt.kind with
      | .Enum b_vs =>
        b_vs.map (fun (_, d, _) => d) == k_vs.map (·.discriminant.value)
      | _ => false
    | .error _ => true
  | _ => true

/-- Reverse alignment check ensuring every `.Enum` in `bundle.adts` originates from a non-`OwnedBox`
    `.Enum` declaration in `krate.typeDecls` at the same `adt.id`. -/
def checkBundleEnumBack (krate : MiniRust.LLBC.Reg.Crate) (adt : PolyAdtDecl) : Bool :=
  match adt.kind with
  | .Enum _ =>
    match (krate.typeDecls[adt.id]?).join with
    | some td =>
      !(td.itemMeta.langItem == some "OwnedBox") &&
      match td.kind with
      | .Enum _ => true
      | _ => false
    | none => false
  | _ => true

/-- Bidirectional computable alignment between `krate.typeDecls` and `bundle.adts` for all enums. -/
def checkCrateBundleEnumsAlign (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle) : Bool :=
  (krate.typeDecls.toList.zipIdx.all fun (td?, id) =>
    match td? with
    | some td => checkEnumDeclAlign bundle id td
    | none => true) &&
  bundle.adts.toList.all (checkBundleEnumBack krate)

/-- Computable `PolyTyId` finder scanning `bundle.polyTypes` for a `TyLowers` witness of erased `ty`. -/
def findLoweredPolyTyId? (krate : _root_.MiniRust.LLBC.Crate) (ptrSize : Nat)
    (bundle : PolyBundle) (ty : _root_.MiniRust.LLBC.Ty) : Option PolyTyId :=
  (List.range bundle.polyTypes.size).find? (fun ptId => LLBC.checkTyLowers krate ptrSize bundle ty ptId)

theorem findLoweredPolyTyId?_lowers {krate : _root_.MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {ty : _root_.MiniRust.LLBC.Ty} {ptId : PolyTyId}
    (h : findLoweredPolyTyId? krate ptrSize bundle ty = some ptId) :
    LLBC.TyLowers krate ptrSize bundle ty ptId :=
  List.find?_some h

theorem findAdt?_ok_of_resolvePoly?
    {T : Type} [Target T] {bundle : PolyBundle} {env : MonoEnv}
    {ptId : PolyTyId} {declId : Nat} {tArgs : List PolyTyId}
    {cArgs : List PolyConst} {trArgs : List TraitRefId}
    {allowPo : Bool} {fuel : Nat} {r : ResolvedTy}
    (hget : getPolyTy? bundle ptId = .ok (.Adt declId tArgs cArgs trArgs))
    (hres : MiniRust.Poly.resolvePoly? T bundle env ptId allowPo (fuel + 1) = .ok r) :
    ∃ adt, findAdt? bundle declId = .ok adt := by
  rw [MiniRust.Poly.resolvePoly?.eq_def] at hres
  simp only [hget, bind, Except.bind] at hres
  cases hadt : findAdt? bundle declId with
  | error e => simp [hadt] at hres
  | ok adt => exact ⟨adt, rfl⟩

theorem checkCrateBundleEnumsAlign_forward {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle}
    (halign : checkCrateBundleEnumsAlign krate bundle = true)
    {id : Nat} {td : MiniRust.LLBC.Reg.TypeDecl} {k_vs : List MiniRust.LLBC.Reg.VariantDecl}
    (htd : (krate.typeDecls[id]?).join = some td) (hkind : td.kind = .Enum k_vs) :
    (k_vs.map (·.discriminant.value)).Nodup ∧
    (∀ vd ∈ k_vs, (_root_.Aeneas.Std.IScalar.ofInt? 64 .I128 vd.discriminant.value).isSome = true) ∧
    (∀ adt, findAdt? bundle id = .ok adt →
      ∃ b_vs,
        adt.isBox = false ∧
        adt.kind = .Enum b_vs ∧
        b_vs.map (fun (_, d, _) => d) = k_vs.map (·.discriminant.value)) := by
  unfold checkCrateBundleEnumsAlign at halign
  have h1 := (Bool.and_eq_true _ _).mp halign
  have hzip_all := List.all_eq_true.mp h1.1
  have htd_list : (krate.typeDecls.toList[id]?).join = some td := by simpa using htd
  cases hget : krate.typeDecls.toList[id]? with
  | none => rw [hget] at htd_list; cases htd_list
  | some td? =>
    rw [hget] at htd_list
    cases td? with
    | none => cases htd_list
    | some td₀ =>
      injection htd_list with h0; subst h0
      have hid_lt : id < krate.typeDecls.toList.length := (List.getElem?_eq_some_iff.mp hget).1
      have hmem_zip : (some td₀, id) ∈ krate.typeDecls.toList.zipIdx := by
        rw [List.mem_iff_getElem]
        refine ⟨id, by simpa using hid_lt, ?_⟩
        rw [List.getElem_zipIdx, Nat.zero_add]
        exact Prod.ext (Option.some.inj ((List.getElem?_eq_getElem hid_lt).symm.trans hget)) rfl
      have hchk := hzip_all (some td₀, id) hmem_zip
      dsimp only [checkEnumDeclAlign] at hchk
      rw [hkind] at hchk; dsimp only at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
      refine ⟨hchk.1.1, hchk.1.2, fun adt hadt => ?_⟩
      have hrem := hchk.2
      rw [hadt] at hrem; dsimp only at hrem
      cases hbox : adt.isBox with
      | true => simp [hbox] at hrem
      | false =>
        cases hbk : adt.kind with
        | Enum b_vs =>
          simp only [hbox, hbk, Bool.not_false, Bool.true_and, beq_iff_eq] at hrem
          exact ⟨b_vs, rfl, rfl, hrem⟩
        | _ => simp [hbox, hbk] at hrem

theorem checkCrateBundleEnumsAlign_reverse {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle}
    (halign : checkCrateBundleEnumsAlign krate bundle = true)
    {id : Nat} {adt : PolyAdtDecl} {b_vs : List (String × Int × List PolyTyId)}
    (hadt : findAdt? bundle id = .ok adt) (hkind : adt.kind = .Enum b_vs) :
    ∃ td k_vs,
      (krate.typeDecls[id]?).join = some td ∧
      (td.itemMeta.langItem == some "OwnedBox") = false ∧
      td.kind = .Enum k_vs := by
  unfold checkCrateBundleEnumsAlign at halign
  have h1 := (Bool.and_eq_true _ _).mp halign
  have hadts_all := List.all_eq_true.mp h1.2
  unfold findAdt? at hadt
  cases hf : bundle.adts.toList.find? (fun a : PolyAdtDecl => a.id == id) with
  | none =>
    have hfa : bundle.adts.find? (fun a : PolyAdtDecl => a.id == id) = none := by
      rw [← Array.find?_toList]; exact hf
    simp [hfa] at hadt
  | some a =>
    have hfa : bundle.adts.find? (fun a : PolyAdtDecl => a.id == id) = some a := by
      rw [← Array.find?_toList]; exact hf
    rw [hfa] at hadt
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hadt
    subst hadt
    have hid_b : (a.id == id) = true :=
      @List.find?_some _ (fun x : PolyAdtDecl => x.id == id) _ _ hf
    have hid_eq : a.id = id := beq_iff_eq.mp hid_b
    subst hid_eq
    have hmem : a ∈ bundle.adts.toList := List.mem_of_find?_eq_some hf
    have hchk := hadts_all a hmem
    dsimp only [checkBundleEnumBack] at hchk
    rw [hkind] at hchk; dsimp only at hchk
    cases htd : (krate.typeDecls[a.id]?).join with
    | none => rw [htd] at hchk; cases hchk
    | some td =>
      rw [htd] at hchk; dsimp only at hchk
      cases hown : (td.itemMeta.langItem == some "OwnedBox") with
      | true => simp [hown] at hchk
      | false =>
        cases htk : td.kind with
        | Enum k_vs => exact ⟨td, k_vs, rfl, hown, htk⟩
        | _ => simp [hown, htk] at hchk

/-- Concrete discharger for `BodySoundLinkInputs.hrefId` from `checkCrateBundleEnumsAlign`:
    `variantDiscriminant? bundle ref.id vid = .ok disc` forces `ref.id` to be a non-`OwnedBox`
    `.Enum` in `krate.typeDecls`, which `SymTy.ofLLBCTy?` never alias-unfolds, so `ref.id = tid`. -/
theorem mkHrefId_of_bundleEnumsAlign {krate : MiniRust.LLBC.Reg.Crate} {aliasFuel : Nat}
    {bundle : PolyBundle} (halign : checkCrateBundleEnumsAlign krate bundle = true)
    (dest : MiniRust.LLBC.Reg.Place) (ref : MiniRust.LLBC.Reg.TypeDeclRef) (tid : TypeDeclId)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (vid : VariantId) (disc : Int)
    (hdest : dest.ty = .Adt ref)
    (hpl : placeSymTy? krate aliasFuel dest = some (.adt tid rs ts cs trs))
    (hdisc : variantDiscriminant? bundle ref.id vid = .ok disc) :
    ref.id = tid := by
  unfold variantDiscriminant? at hdisc
  cases hadt : findAdt? bundle ref.id with
  | error _ => rw [hadt] at hdisc; cases hdisc
  | ok adt =>
    rw [hadt] at hdisc; dsimp only [Bind.bind, Except.bind] at hdisc
    cases hbk : adt.kind with
    | Enum b_vs =>
      obtain ⟨td, k_vs, htd, hown, htk⟩ := checkCrateBundleEnumsAlign_reverse halign hadt hbk
      unfold placeSymTy? at hpl
      rw [hdest] at hpl
      rcases Option.map_eq_some_iff.mp hpl with ⟨τ₀, hof, hsub⟩
      rcases ref with ⟨id, ⟨g_ts, g_cs, g_trs, g_rs⟩, b⟩
      dsimp only at htd
      rw [SymTy.ofLLBCTy?.eq_def] at hof; dsimp only at hof
      cases b with
      | some bt =>
        cases bt with
        | Tuple _ =>
          dsimp only at hof
          rcases Option.map_eq_some_iff.mp hof with ⟨_, _, rfl⟩
          rw [SymTy.substRegion] at hsub; cases hsub
        | Str =>
          dsimp only at hof; injection hof with h1; subst h1
          rw [SymTy.substRegion] at hsub; cases hsub
        | Box =>
          have hstr_f : (some BuiltinTy.Box == some BuiltinTy.Str) = false := rfl
          dsimp only at hof
          simp only [hstr_f, Bool.false_eq_true, ↓reduceIte] at hof
          cases g_ts with
          | nil => cases hof
          | cons pt _ =>
            rcases Option.map_eq_some_iff.mp hof with ⟨_, _, rfl⟩
            rw [SymTy.substRegion] at hsub; cases hsub
        | Other s =>
          have hs : (some (BuiltinTy.Other s) == some BuiltinTy.Str) = false := rfl
          have hb : (some (BuiltinTy.Other s) == some BuiltinTy.Box) = false := rfl
          dsimp only at hof
          simp only [hs, hb, htd, hown, htk, Option.map_some, Option.getD_some,
            Bool.false_or, Bool.false_eq_true, ↓reduceIte, bind, Pure.pure,
            Option.bind_eq_some_iff] at hof
          rcases hof with ⟨_, _, _, _, _, _, hτ⟩
          injection hτ with hτ₀; subst hτ₀
          simp only [SymTy.substRegion, SymTy.adt.injEq] at hsub
          exact hsub.1
      | none =>
        have hs : ((none : Option BuiltinTy) == some BuiltinTy.Str) = false := rfl
        have hb : ((none : Option BuiltinTy) == some BuiltinTy.Box) = false := rfl
        dsimp only at hof
        simp only [hs, hb, htd, hown, htk, Option.map_some, Option.getD_some,
          Bool.false_or, Bool.false_eq_true, ↓reduceIte, bind, Pure.pure,
          Option.bind_eq_some_iff] at hof
        rcases hof with ⟨_, _, _, _, _, _, hτ⟩
        injection hτ with hτ₀; subst hτ₀
        simp only [SymTy.substRegion, SymTy.adt.injEq] at hsub
        exact hsub.1
    | _ => simp [hbk] at hdisc

theorem tyLowers_adt_getPolyTy? {krate : _root_.MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {ref : _root_.MiniRust.LLBC.TypeDeclRef} {ptId : PolyTyId}
    (hnBox : ((ref.builtin == some BuiltinTy.Box) ||
      ((LLBC.getTypeDecl? krate ref.id).map LLBC.isBoxTypeDecl |>.getD false)) = false)
    (hnNN : LLBC.isNonNullRef krate ref = false)
    (hnDyn : LLBC.isDynMetadataRef krate ref = false)
    (hnStr : (ref.builtin == some BuiltinTy.Str) = false)
    (hlow : LLBC.TyLowers krate ptrSize bundle (.Adt ref) ptId) :
    ∃ tArgs cArgs trArgs,
      getPolyTy? bundle ptId = .ok (.Adt ref.id tArgs cArgs trArgs) := by
  unfold LLBC.TyLowers LLBC.checkTyLowers at hlow
  rw [LLBC.checkTyLowersAux.eq_def] at hlow
  dsimp only at hlow
  cases hget : bundle.polyTypes[ptId]? with
  | none => rw [hget] at hlow; cases hlow
  | some def_ =>
    rw [hget] at hlow; dsimp only at hlow
    simp only [hnBox, hnNN, hnDyn, hnStr, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hlow
    cases def_ with
    | Adt did tArgs cArgs trArgs =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hlow
      rcases hlow with ⟨⟨⟨hdid, _⟩, _⟩, _⟩
      subst hdid
      have hlt : ptId < bundle.polyTypes.size := (Array.getElem?_eq_some_iff.mp hget).1
      refine ⟨tArgs, cArgs, trArgs, ?_⟩
      unfold getPolyTy?
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have heq : bundle.polyTypes[ptId] = .Adt ref.id tArgs cArgs trArgs :=
        Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hget)
      rw [heq]; rfl
    | _ => cases hlow

theorem resolvePolyTy?_of_instCtx_resolvePoly? {T : Type} [Target T]
    {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {ptId : PolyTyId} {r : ResolvedTy}
    (hres : κ.resolvePoly? ptId false 64 = .ok r) :
    MiniRust.Poly.resolvePolyTy? T pc.bundle κ.monoEnv ptId = .ok r.ty := by
  unfold MiniRust.Poly.resolvePolyTy?
  unfold InstCtx.resolvePoly? at hres
  rw [hres]; rfl

theorem instCtx_resolvePoly?_of_resolvePolyTy? {T : Type} [Target T]
    {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {ptId : PolyTyId} {mPt : MiniRust.Ty}
    (hres : MiniRust.Poly.resolvePolyTy? T pc.bundle κ.monoEnv ptId = .ok mPt) :
    ∃ r : ResolvedTy, κ.resolvePoly? ptId false 64 = .ok r ∧ r.ty = mPt := by
  unfold MiniRust.Poly.resolvePolyTy? at hres
  unfold InstCtx.resolvePoly?
  cases hr : MiniRust.Poly.resolvePoly? T pc.bundle κ.monoEnv ptId false 64 with
  | error _ => rw [hr] at hres; cases hres
  | ok r =>
    rw [hr] at hres
    injection hres with hty
    exact ⟨r, rfl, hty⟩

theorem mapM_enum_variants_fst {α β ε : Type}
    (g : List α → Except ε β) :
    ∀ (b_vs : List (String × Int × List α)) (rVariants : List (Int × β)),
      b_vs.mapM (fun (_, disc, fs) => do
        let rFs ← g fs
        pure (disc, rFs)) = .ok rVariants →
      rVariants.map Prod.fst = b_vs.map (fun (_, d, _) => d) := by
  have loop_spec : ∀ (xs : List (String × Int × List α)) (acc : List (Int × β)) (out : List (Int × β)),
      List.mapM.loop (m := Except ε) (fun (_, disc, fs) => do
        let rFs ← g fs
        pure (disc, rFs)) xs acc = .ok out →
      out.map Prod.fst = acc.reverse.map Prod.fst ++ xs.map (fun (_, d, _) => d) := by
    intro xs
    induction xs with
    | nil =>
      intro acc out h
      simp only [List.mapM.loop, Pure.pure, Except.pure, Except.ok.injEq] at h
      subst h; simp
    | cons hd tl ih =>
      rcases hd with ⟨nm, disc, fs⟩
      intro acc out h
      simp only [List.mapM.loop, Bind.bind, Except.bind] at h
      cases hg : g fs with
      | error _ => rw [hg] at h; cases h
      | ok rFs =>
        rw [hg] at h; dsimp only [Pure.pure, Except.pure] at h
        simpa [List.reverse_cons, List.map_append] using ih ((disc, rFs) :: acc) out h
  intro b_vs rVariants h
  simpa [List.mapM] using loop_spec b_vs [] rVariants h

theorem mem_of_nodup_subset_eq_len {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α},
      xs.Nodup →
      xs.length = ys.length →
      (∀ x ∈ xs, x ∈ ys) →
      ∀ y ∈ ys, y ∈ xs
  | [], [], _, _, _, _, hy => False.elim (List.not_mem_nil hy)
  | [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | x :: xs, ys, hnd, hlen, hsub, y, hy => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hx_not, hnd_xs⟩
    have hx_ys : x ∈ ys := hsub x (.head _)
    obtain ⟨ys₁, ys₂, rfl⟩ := List.append_of_mem hx_ys
    by_cases hyx : y = x
    · subst hyx; exact .head _
    · have hsub_xs : ∀ z ∈ xs, z ∈ ys₁ ++ ys₂ := by
        intro z hz
        have hzy : z ∈ ys₁ ++ x :: ys₂ := hsub z (.tail _ hz)
        rcases List.mem_append.mp hzy with h1 | h2
        · exact List.mem_append_left _ h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact False.elim (hx_not hz)
          · exact List.mem_append_right _ h3
      have hlen_xs : xs.length = (ys₁ ++ ys₂).length := by
        simp only [List.length_cons, List.length_append] at hlen ⊢
        omega
      have hy_rem : y ∈ ys₁ ++ ys₂ := by
        rcases List.mem_append.mp hy with h1 | h2
        · exact List.mem_append_left _ h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact False.elim (hyx rfl)
          · exact List.mem_append_right _ h3
      exact .tail _ (mem_of_nodup_subset_eq_len hnd_xs hlen_xs hsub_xs y hy_rem)

theorem specMap_get_mem_fst {V : Type} {m : SpecMap Int V} {k : Int} {v : V}
    (h : m.get k = some v) : k ∈ m.entries.map Prod.fst := by
  unfold SpecMap.get at h
  cases hf : m.entries.find? (fun p => compare p.1 k == .eq) with
  | none => simp [hf] at h
  | some p =>
    have hp_mem : p ∈ m.entries := List.mem_of_find?_eq_some hf
    have hcmp_b : (compare p.1 k == .eq) = true :=
      @List.find?_some _ (fun q : Int × V => compare q.1 k == .eq) _ _ hf
    have hcmp : compare p.1 k = .eq := beq_iff_eq.mp hcmp_b
    have hpk : p.1 = k := Int.compare_eq_eq.mp hcmp
    rw [← hpk]
    exact List.mem_map_of_mem hp_mem

theorem live_place_pts_variant_mem_rVariants {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p_sub : MrPlace) (dq : DFrac)
    (d : Int) (data : MrValue) (variants : SpecMap Int Variant)
    (dt : IntType) (d_m : Discriminator) (sz : Size) (al : Align)
    {β : Type} (rVariants : List (Int × β))
    (hlen : variants.entries.length = rVariants.length)
    (hnd : (rVariants.map Prod.fst).Nodup)
    (hget_all : ∀ d' rFs, (d', rFs) ∈ rVariants → ∃ var, variants.get d' = some var) :
    live_place_pts T env p_sub dq (.Variant d data) (.Enum variants dt d_m sz al) ⊢@{IProp GF}
      ⌜d ∈ rVariants.map Prod.fst⌝ ∗
      live_place_pts T env p_sub dq (.Variant d data) (.Enum variants dt d_m sz al) := by
  unfold live_place_pts
  iintro ⟨%bs, %hdec, Hraw, #Hvv⟩
  have hvar_prop : val_valid T env (.Variant d data) (.Enum variants dt d_m sz al) ⊢@{IProp GF}
      ⌜∃ var, variants.get d = some var⌝ := by
    rw [val_valid.eq_def]
    dsimp only
    cases hvar : variants.get d with
    | none => iintro %hf; exact False.elim hf
    | some var =>
      rcases var with ⟨vty, _⟩
      iintro _; ipureintro; exact ⟨⟨vty, _⟩, rfl⟩
  ihave %hvar_ex := hvar_prop $$ Hvv
  obtain ⟨var, hvar⟩ := hvar_ex
  have hd_entries : d ∈ variants.entries.map Prod.fst := specMap_get_mem_fst hvar
  have hsub : ∀ x ∈ rVariants.map Prod.fst, x ∈ variants.entries.map Prod.fst := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨⟨d', rFs⟩, hm, rfl⟩
    obtain ⟨var', hvar'⟩ := hget_all d' rFs hm
    exact specMap_get_mem_fst hvar'
  have hd_mem : d ∈ rVariants.map Prod.fst :=
    mem_of_nodup_subset_eq_len hnd (by simp [hlen]) hsub d hd_entries
  isplitr; · ipureintro; exact hd_mem
  iexists bs
  isplitr; · ipureintro; exact hdec
  iframe Hraw Hvv

private theorem valMatchesErasedTy_variant_enum_aux {krate : MiniRust.LLBC.Reg.Crate}
    {opaqueAdts : List TypeDeclId} {tyId : TypeDeclId} {vid : VariantId}
    {disc : Int} {fs : List SymVal} :
    ∀ (fuel : Nat) (adtTy : SymTy),
      valMatchesErasedTy krate opaqueAdts (.variant tyId vid disc fs) adtTy fuel = true →
      ∃ td k_vs vd,
        (krate.typeDecls[tyId]?).join = some td ∧
        td.kind = .Enum k_vs ∧
        k_vs[vid]? = some vd ∧
        vd.discriminant.value = disc
  | 0, _, h => by simp [valMatchesErasedTy] at h
  | fuel + 1, adtTy, h => by
    cases adtTy with
    | pattern base _ =>
      rw [valMatchesErasedTy.eq_def] at h; dsimp only [Bool.false_or] at h
      exact valMatchesErasedTy_variant_enum_aux fuel base h
    | adt _ _ _ _ _ =>
      rw [valMatchesErasedTy.eq_def] at h; dsimp only at h
      split at h
      · cases h
      · cases htd : (krate.typeDecls[tyId]?).join with
        | none => simp [htd] at h
        | some td =>
          simp only [htd] at h
          split at h
          · cases h
          · split at h
            · cases h
            · cases htk : td.kind with
              | Enum k_vs =>
                simp only [htk] at h
                cases hvid : k_vs[vid]? with
                | none => simp [hvid] at h
                | some vd =>
                  simp only [hvid] at h
                  by_cases hdisc : (vd.discriminant.value == disc) = true
                  · exact ⟨td, k_vs, vd, rfl, htk, hvid, beq_iff_eq.mp hdisc⟩
                  · simp [hdisc] at h
              | _ => simp [htk] at h
    | _ =>
      rw [valMatchesErasedTy.eq_def] at h; cases h

theorem readTargetVal_variant_enum_inv {Eff : _root_.ITree.Effect.{0}}
    {krate : MiniRust.LLBC.Reg.Crate} {opaqueAdts : List TypeDeclId}
    {fd : MiniRust.LLBC.Reg.FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    {t : SymReadTarget} {tyId : TypeDeclId} {vid : VariantId}
    {disc : Int} {fs : List SymVal} {adtTy : SymTy}
    (hread : ReadTargetVal krate opaqueAdts ctx sglob Ω t (.variant tyId vid disc fs) adtTy) :
    ∃ td k_vs vd,
      (krate.typeDecls[tyId]?).join = some td ∧
      td.kind = .Enum k_vs ∧
      k_vs[vid]? = some vd ∧
      vd.discriminant.value = disc := by
  have hsem : semValMatchesErasedTy krate opaqueAdts (.variant tyId vid disc fs) adtTy = true := by
    cases hread with
    | hole _ _ _ hty => exact hty
    | staticLoan _ _ _ _ hm _ => exact semValMatchesErasedTy_of_valMatches hm
    | globalBase _ hm _ => exact semValMatchesErasedTy_of_valMatches hm
  dsimp only [semValMatchesErasedTy] at hsem
  rw [Bool.or_false] at hsem
  exact valMatchesErasedTy_variant_enum_aux 32 adtTy hsem

private theorem nodup_getElem_inj {α : Type} :
    ∀ {xs : List α} (_hnd : xs.Nodup) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      xs[i]'hi = xs[j]'hj → i = j
  | [], _, i, _, hi, _, _ => False.elim (Nat.not_lt_zero i hi)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnd
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hmem : xs[j]'(Nat.lt_of_succ_lt_succ hj) ∈ xs := List.getElem_mem _
    rw [← heq] at hmem
    exact False.elim (hnd.1 hmem)
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnd
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hmem : xs[i]'(Nat.lt_of_succ_lt_succ hi) ∈ xs := List.getElem_mem _
    rw [heq] at hmem
    exact False.elim (hnd.1 hmem)
  | x :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    dsimp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ (nodup_getElem_inj hnd.2 _ _ heq)

theorem expandSymEnum_find_branch_inv {krate : MiniRust.LLBC.Reg.Crate}
    {opaqueAdts : List TypeDeclId} {Ω₁ : SymState} {t : SymLoanTarget}
    {tyId : TypeDeclId} {enumBranches : List ExpandEnumBranch}
    {disc : Int} {br : ExpandEnumBranch}
    (hex : ExpandSymEnum krate opaqueAdts Ω₁ t tyId enumBranches)
    (hfind : enumBranches.find? (fun b => b.disc == disc) = some br)
    (hnd_of_enum : ∀ td k_vs, (krate.typeDecls[tyId]?).join = some td → td.kind = .Enum k_vs →
      (k_vs.map (·.discriminant.value)).Nodup) :
    ∃ td k_vs vd,
      (krate.typeDecls[tyId]?).join = some td ∧
      td.kind = .Enum k_vs ∧
      vd ∈ k_vs ∧
      vd.discriminant.value = disc ∧
      br ∈ enumBranches ∧
      br.disc = disc ∧
      (∀ br' ∈ enumBranches, br'.disc = disc → br' = br) := by
  have hbr_mem : br ∈ enumBranches := List.mem_of_find?_eq_some hfind
  have hbr_b : (br.disc == disc) = true :=
    @List.find?_some _ (fun b : ExpandEnumBranch => b.disc == disc) _ _ hfind
  have hbr_disc : br.disc = disc := beq_iff_eq.mp hbr_b
  have hcommon : ∃ (td : MiniRust.LLBC.Reg.TypeDecl) (k_vs : List MiniRust.LLBC.Reg.VariantDecl),
      (krate.typeDecls[tyId]?).join = some td ∧
      td.kind = .Enum k_vs ∧
      enumBranches.length = k_vs.length ∧
      (∀ (i : Nat) (hi : i < k_vs.length) (b : ExpandEnumBranch),
        enumBranches[i]? = some b → b.disc = (k_vs[i]'hi).discriminant.value) := by
    cases hex with
    | expandSym _ _ _ _ htd _ _ htk hlen hsp =>
      exact ⟨_, _, htd, htk, hlen, fun i hi b hb => (hsp i hi b hb).2.1⟩
    | expandSymB _ _ _ _ htd _ _ htk _ hlen hsp =>
      exact ⟨_, _, htd, htk, hlen, fun i hi b hb => (hsp i hi b hb).2.1⟩
  obtain ⟨td, k_vs, htd, htk, hlen, hsp⟩ := hcommon
  have hnd : (k_vs.map (·.discriminant.value)).Nodup := hnd_of_enum td k_vs htd htk
  obtain ⟨i, hbi⟩ := List.mem_iff_getElem?.mp hbr_mem
  have hi_lt : i < k_vs.length := hlen ▸ (List.getElem?_eq_some_iff.mp hbi).1
  have hvd_disc : (k_vs[i]'hi_lt).discriminant.value = disc :=
    (hsp i hi_lt br hbi).symm.trans hbr_disc
  refine ⟨td, k_vs, k_vs[i]'hi_lt, htd, htk, List.getElem_mem hi_lt, hvd_disc, hbr_mem, hbr_disc, ?_⟩
  intro br' hbr'_mem hbr'_disc
  obtain ⟨j, hbj⟩ := List.mem_iff_getElem?.mp hbr'_mem
  have hj_lt : j < k_vs.length := hlen ▸ (List.getElem?_eq_some_iff.mp hbj).1
  have hvd'_disc : (k_vs[j]'hj_lt).discriminant.value = disc :=
    (hsp j hj_lt br' hbj).symm.trans hbr'_disc
  have hij : i = j := by
    have hmap_i : (k_vs.map (·.discriminant.value))[i]'(by simp [hi_lt]) = disc := by
      simp [hvd_disc]
    have hmap_j : (k_vs.map (·.discriminant.value))[j]'(by simp [hj_lt]) = disc := by
      simp [hvd'_disc]
    exact nodup_getElem_inj hnd (by simp [hi_lt]) (by simp [hj_lt]) (hmap_i.trans hmap_j.symm)
  subst hij
  rw [hbi] at hbj
  exact Option.some.inj hbj.symm

theorem readTargetVal_of_symEnumHole {Eff : _root_.ITree.Effect.{0}}
    {krate : MiniRust.LLBC.Reg.Crate} {opaqueAdts : List TypeDeclId}
    {fd : MiniRust.LLBC.Reg.FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω₁ : SymState}
    {h_scrut : SymHole} {v : SymVal} {σ : SymId} {tyId : TypeDeclId}
    {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    (hread : (SymReadTarget.symHole h_scrut).read? Ω₁ = some v)
    (hsym : v = .sym σ (.adt tyId rs ts cs trs) ∨ v = .symB σ (.adt tyId rs ts cs trs)) :
    ReadTargetVal krate opaqueAdts ctx sglob Ω₁ (.symHole h_scrut) v (.adt tyId rs ts cs trs) := by
  refine .hole rfl hread (by rcases hsym with rfl | rfl <;> rfl) ?_
  apply semValMatchesErasedTy_of_valMatches
  rcases hsym with rfl | rfl <;>
    (rw [valMatchesErasedTy.eq_def]; dsimp only [eqErasedRegionsB]; exact beq_self_eq_true _)

end CrateBundleEnumAlign

/-! ## Section 2: Computable Statement-Tree AST Well-Formedness (`hclosed`, `hbodyWf`, `hstmtToRval`, `hstmtToSwitchOp`) -/

section ComputableStmtBodyAstWf

mutual
  /-- Generic computable statement-tree walker checking `onNode` on every statement in a tree. -/
  def checkStmtTree (onNode : MiniRust.LLBC.Reg.Statement → Bool) :
      MiniRust.LLBC.Reg.Statement → Bool
    | s@(.Switch _ brs) => onNode s && checkBlockListTree onNode brs
    | s@(.Drop _ _ _ ⟨uw_ss⟩) | s@(.Assert _ ⟨uw_ss⟩) | s@(.Call _ _ ⟨uw_ss⟩)
    | s@(.Panic _ ⟨uw_ss⟩) | s@(.Loop ⟨uw_ss⟩) =>
      onNode s && checkStmtsTree onNode uw_ss
    | s => onNode s
  termination_by s => sizeOf s

  def checkStmtsTree (onNode : MiniRust.LLBC.Reg.Statement → Bool) :
      List MiniRust.LLBC.Reg.Statement → Bool
    | [] => true
    | s :: ss => checkStmtTree onNode s && checkStmtsTree onNode ss
  termination_by ss => sizeOf ss

  def checkBlockListTree (onNode : MiniRust.LLBC.Reg.Statement → Bool) :
      List MiniRust.LLBC.Reg.Block → Bool
    | [] => true
    | ⟨b_ss⟩ :: bs => checkStmtsTree onNode b_ss && checkBlockListTree onNode bs
  termination_by bs => sizeOf bs
end

theorem checkStmtTree_onNode {onNode : MiniRust.LLBC.Reg.Statement → Bool}
    {s : MiniRust.LLBC.Reg.Statement} (h : checkStmtTree onNode s = true) :
    onNode s = true := by
  unfold checkStmtTree at h
  split at h <;> first | exact ((Bool.and_eq_true _ _).mp h).1 | exact h

theorem checkStmtsTree_mem {onNode : MiniRust.LLBC.Reg.Statement → Bool} :
    ∀ {ss : List MiniRust.LLBC.Reg.Statement},
      checkStmtsTree onNode ss = true → ∀ s ∈ ss, checkStmtTree onNode s = true
  | [], _, _, hs => False.elim (List.not_mem_nil hs)
  | _ :: _, h, s, hs => by
    unfold checkStmtsTree at h
    have ⟨h0, hrest⟩ := (Bool.and_eq_true _ _).mp h
    rcases List.mem_cons.mp hs with rfl | htl
    · exact h0
    · exact checkStmtsTree_mem hrest s htl

theorem checkBlockListTree_mem {onNode : MiniRust.LLBC.Reg.Statement → Bool} :
    ∀ {brs : List MiniRust.LLBC.Reg.Block},
      checkBlockListTree onNode brs = true →
      ∀ b ∈ brs, ∀ s ∈ b.statements, checkStmtTree onNode s = true
  | [], _, _, hb, _, _ => False.elim (List.not_mem_nil hb)
  | ⟨_⟩ :: _, h, b, hb, s, hs => by
    unfold checkBlockListTree at h
    have ⟨h0, hrest⟩ := (Bool.and_eq_true _ _).mp h
    rcases List.mem_cons.mp hb with rfl | htl
    · exact checkStmtsTree_mem h0 s hs
    · exact checkBlockListTree_mem hrest b htl s hs

theorem checkStmtTree_closed (onNode : MiniRust.LLBC.Reg.Statement → Bool) :
    StmtPredClosed (fun s => checkStmtTree onNode s = true) := by
  refine ⟨fun ⟨b_ss⟩ h s hs => ?_, fun d brs h b hb s hs => ?_⟩
  · unfold checkStmtTree at h
    exact checkStmtsTree_mem ((Bool.and_eq_true _ _).mp h).2 s hs
  · unfold checkStmtTree at h
    exact checkBlockListTree_mem ((Bool.and_eq_true _ _).mp h).2 b hb s hs

def checkPlaceAndFdAstWf (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl)
    (aliasFuel : Nat) (pl : MiniRust.LLBC.Reg.Place) : Bool :=
  checkPlaceAstWf krate fd aliasFuel pl && fdPlaceAstWf krate fd aliasFuel pl

def checkOperandAndFdAstWf (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl)
    (aliasFuel : Nat) (op : MiniRust.LLBC.Reg.Operand) : Bool :=
  checkOperandAstWf krate fd aliasFuel op && fdOperandAstWf krate fd aliasFuel op

def isBoxAggregateRval (krate : MiniRust.LLBC.Reg.Crate) (destTy : MiniRust.LLBC.Reg.Ty)
    (rv : MiniRust.LLBC.Reg.Rvalue) : Bool :=
  LLBC.isLoweredBoxTy krate.erase destTy.erase &&
    match rv with
    | .Aggregate (.Adt _ none none) (_ :: _) => true
    | _ => false

def checkStmtAstNodeWith (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle)
    (checkPlace : MiniRust.LLBC.Reg.Place → Bool)
    (checkRval : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Bool)
    (checkOp : MiniRust.LLBC.Reg.Operand → Bool) : MiniRust.LLBC.Reg.Statement → Bool
  | .Assign dest rv =>
    checkPlace dest &&
    (if isBoxAggregateRval krate dest.ty rv then
      match rv with
      | .Aggregate _ ops => ops.all checkOp
      | _ => true
    else
      checkRval rv dest.ty &&
      (findLoweredPolyTyId? krate.erase 8 bundle dest.ty.erase).isSome)
  | .SetDiscriminant pl _ | .PlaceMention pl | .Drop pl _ _ _ =>
    checkPlace pl
  | .Assert a _ =>
    checkOp a.cond
  | .Call call dest _ =>
    checkPlace dest && call.args.all checkOp
  | .Switch data _ =>
    checkOp data.scrutinee &&
    match data.scrutinee with
    | .Copy pl =>
      if LLBC.isEnumPlaceTy krate.erase pl.ty.erase then
        checkPlace pl &&
        checkRval (.Discriminant pl) (.Scalar (.Integer (.Signed .I128))) &&
        (findLoweredPolyTyId? krate.erase 8 bundle pl.ty.erase).isSome
      else true
    | _ => true
  | _ => true

def checkStmtBodyAstWfWith (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle)
    (checkPlace : MiniRust.LLBC.Reg.Place → Bool)
    (checkRval : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Bool)
    (checkOp : MiniRust.LLBC.Reg.Operand → Bool) : MiniRust.LLBC.Reg.Statement → Bool :=
  checkStmtTree (checkStmtAstNodeWith krate bundle checkPlace checkRval checkOp)

def checkStmtsBodyAstWfWith (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle)
    (checkPlace : MiniRust.LLBC.Reg.Place → Bool)
    (checkRval : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Bool)
    (checkOp : MiniRust.LLBC.Reg.Operand → Bool) : List MiniRust.LLBC.Reg.Statement → Bool :=
  checkStmtsTree (checkStmtAstNodeWith krate bundle checkPlace checkRval checkOp)

def checkBlockListBodyAstWfWith (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle)
    (checkPlace : MiniRust.LLBC.Reg.Place → Bool)
    (checkRval : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Bool)
    (checkOp : MiniRust.LLBC.Reg.Operand → Bool) : List MiniRust.LLBC.Reg.Block → Bool :=
  checkBlockListTree (checkStmtAstNodeWith krate bundle checkPlace checkRval checkOp)

/-- Concrete statement AST checker instantiated at `checkPlaceAndFdAstWf`, `checkRvalAstWf`, and
    `checkOperandAndFdAstWf` (`fd`-scoped, Batch 129 `[Companion-3]` + Pass-5 `hpl_ast`). -/
def checkStmtBodyAstWf (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle)
    (fd : MiniRust.LLBC.Reg.FunDecl) (aliasFuel : Nat) (s : MiniRust.LLBC.Reg.Statement) : Bool :=
  checkStmtBodyAstWfWith krate bundle
    (checkPlaceAndFdAstWf krate fd aliasFuel)
    (checkRvalAstWf krate fd aliasFuel)
    (checkOperandAndFdAstWf krate fd aliasFuel) s

def checkStmtsBodyAstWf (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle)
    (fd : MiniRust.LLBC.Reg.FunDecl) (aliasFuel : Nat) (ss : List MiniRust.LLBC.Reg.Statement) : Bool :=
  checkStmtsBodyAstWfWith krate bundle
    (checkPlaceAndFdAstWf krate fd aliasFuel)
    (checkRvalAstWf krate fd aliasFuel)
    (checkOperandAndFdAstWf krate fd aliasFuel) ss

def checkBlockListBodyAstWf (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle)
    (fd : MiniRust.LLBC.Reg.FunDecl) (aliasFuel : Nat) (brs : List MiniRust.LLBC.Reg.Block) : Bool :=
  checkBlockListBodyAstWfWith krate bundle
    (checkPlaceAndFdAstWf krate fd aliasFuel)
    (checkRvalAstWf krate fd aliasFuel)
    (checkOperandAndFdAstWf krate fd aliasFuel) brs

def checkFunBodyAstWf (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle)
    (aliasFuel : Nat) (fd : MiniRust.LLBC.Reg.FunDecl) : Bool :=
  match fd.body with
  | some sb => checkStmtsBodyAstWf krate bundle fd aliasFuel sb.body.statements
  | none => true

/-- Canonical `fd`-scoped `stmtWf` predicate for `BodySoundLinkInputs`. -/
def stmtBodyAstWf (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle)
    (fd : MiniRust.LLBC.Reg.FunDecl) (aliasFuel : Nat) : MiniRust.LLBC.Reg.Statement → Prop :=
  fun s => checkStmtBodyAstWf krate bundle fd aliasFuel s = true

theorem checkStmtsBodyAstWfWith_mem {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle}
    {checkPlace : MiniRust.LLBC.Reg.Place → Bool}
    {checkRval : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Bool}
    {checkOp : MiniRust.LLBC.Reg.Operand → Bool}
    {ss : List MiniRust.LLBC.Reg.Statement}
    (h : checkStmtsBodyAstWfWith krate bundle checkPlace checkRval checkOp ss = true) :
    ∀ s ∈ ss, checkStmtBodyAstWfWith krate bundle checkPlace checkRval checkOp s = true :=
  checkStmtsTree_mem h

theorem checkBlockListBodyAstWfWith_mem {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle}
    {checkPlace : MiniRust.LLBC.Reg.Place → Bool}
    {checkRval : MiniRust.LLBC.Reg.Rvalue → MiniRust.LLBC.Reg.Ty → Bool}
    {checkOp : MiniRust.LLBC.Reg.Operand → Bool}
    {brs : List MiniRust.LLBC.Reg.Block}
    (h : checkBlockListBodyAstWfWith krate bundle checkPlace checkRval checkOp brs = true) :
    ∀ b ∈ brs, ∀ s ∈ b.statements, checkStmtBodyAstWfWith krate bundle checkPlace checkRval checkOp s = true :=
  checkBlockListTree_mem h

theorem mkStmtWfClosed (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle)
    (fd : MiniRust.LLBC.Reg.FunDecl) (aliasFuel : Nat) :
    StmtPredClosed (stmtBodyAstWf krate bundle fd aliasFuel) :=
  checkStmtTree_closed _

theorem mkBodyStmtWf_of_check
    {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle} {aliasFuel : Nat}
    {fd : MiniRust.LLBC.Reg.FunDecl}
    (hfun : checkFunBodyAstWf krate bundle aliasFuel fd = true) :
    ∀ s ∈ (fd.body.map (fun sb => sb.body.statements)).getD [],
      stmtBodyAstWf krate bundle fd aliasFuel s := by
  unfold checkFunBodyAstWf checkStmtsBodyAstWf checkStmtsBodyAstWfWith at hfun
  cases hsb : fd.body with
  | none => intro s hs; simp at hs
  | some sb =>
    rw [hsb] at hfun
    simpa using checkStmtsTree_mem hfun

theorem mkStmtToRvalWf {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle}
    {fd : MiniRust.LLBC.Reg.FunDecl} {aliasFuel : Nat}
    (dest : MiniRust.LLBC.Reg.Place) (rv : MiniRust.LLBC.Reg.Rvalue)
    (hnotBox : LLBC.isLoweredBoxTy krate.erase dest.ty.erase = false ∨
      ∀ ref ptrOp extraOps, rv ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps))
    (h : stmtBodyAstWf krate bundle fd aliasFuel (.Assign dest rv)) :
    checkRvalAstWf krate fd aliasFuel rv dest.ty = true ∧
    ∃ pty, LLBC.TyLowers krate.erase 8 bundle dest.ty.erase pty := by
  have hboxF : isBoxAggregateRval krate dest.ty rv = false := by
    unfold isBoxAggregateRval
    rcases hnotBox with h1 | h2
    · simp [h1]
    · cases rv with
      | Aggregate ak ops =>
        cases ak with
        | Adt ref vid? fid? =>
          cases vid? with
          | none =>
            cases fid? with
            | none =>
              cases ops with
              | nil => simp
              | cons ptrOp extraOps => exact False.elim (h2 ref ptrOp extraOps rfl)
            | some _ => simp
          | some _ => simp
        | _ => simp
      | _ => simp
  have hnode := checkStmtTree_onNode h
  dsimp only [checkStmtAstNodeWith] at hnode
  rw [hboxF] at hnode
  dsimp only [Bool.false_eq_true, ↓reduceIte] at hnode
  have ⟨_, hrest⟩ := (Bool.and_eq_true _ _).mp hnode
  have ⟨hrv, h3⟩ := (Bool.and_eq_true _ _).mp hrest
  obtain ⟨pty, hpt⟩ := Option.isSome_iff_exists.mp h3
  exact ⟨hrv, pty, findLoweredPolyTyId?_lowers hpt⟩

theorem mkStmtToAssignPlaceWf {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle}
    {fd : MiniRust.LLBC.Reg.FunDecl} {aliasFuel : Nat}
    (dest : MiniRust.LLBC.Reg.Place) (rv : MiniRust.LLBC.Reg.Rvalue)
    (h : stmtBodyAstWf krate bundle fd aliasFuel (.Assign dest rv)) :
    checkPlaceAstWf krate fd aliasFuel dest = true ∧
    fdPlaceAstWf krate fd aliasFuel dest = true := by
  have hnode := checkStmtTree_onNode h
  dsimp only [checkStmtAstNodeWith, checkPlaceAndFdAstWf] at hnode
  exact (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hnode).1

theorem mkStmtToSetDiscrPlaceWf {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle}
    {fd : MiniRust.LLBC.Reg.FunDecl} {aliasFuel : Nat}
    (pl : MiniRust.LLBC.Reg.Place) (vid : VariantId)
    (h : stmtBodyAstWf krate bundle fd aliasFuel (.SetDiscriminant pl vid)) :
    checkPlaceAstWf krate fd aliasFuel pl = true ∧
    fdPlaceAstWf krate fd aliasFuel pl = true :=
  (Bool.and_eq_true _ _).mp (checkStmtTree_onNode h)

theorem mkStmtToPlaceMentionWf {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle}
    {fd : MiniRust.LLBC.Reg.FunDecl} {aliasFuel : Nat}
    (pl : MiniRust.LLBC.Reg.Place)
    (h : stmtBodyAstWf krate bundle fd aliasFuel (.PlaceMention pl)) :
    checkPlaceAstWf krate fd aliasFuel pl = true ∧
    fdPlaceAstWf krate fd aliasFuel pl = true :=
  (Bool.and_eq_true _ _).mp (checkStmtTree_onNode h)

theorem mkStmtToDropPlaceWf {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle}
    {fd : MiniRust.LLBC.Reg.FunDecl} {aliasFuel : Nat}
    (pl : MiniRust.LLBC.Reg.Place) (fnPtr : MiniRust.LLBC.Reg.FnPtr) (kind : DropKind)
    (uw : MiniRust.LLBC.Reg.Block)
    (h : stmtBodyAstWf krate bundle fd aliasFuel (.Drop pl fnPtr kind uw)) :
    checkPlaceAstWf krate fd aliasFuel pl = true ∧
    fdPlaceAstWf krate fd aliasFuel pl = true :=
  (Bool.and_eq_true _ _).mp (checkStmtTree_onNode h)

theorem mkStmtToAssertOpWf {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle}
    {fd : MiniRust.LLBC.Reg.FunDecl} {aliasFuel : Nat}
    (a : MiniRust.LLBC.Reg.AssertData) (uw : MiniRust.LLBC.Reg.Block)
    (h : stmtBodyAstWf krate bundle fd aliasFuel (.Assert a uw)) :
    checkOperandAstWf krate fd aliasFuel a.cond = true ∧
    fdOperandAstWf krate fd aliasFuel a.cond = true :=
  (Bool.and_eq_true _ _).mp (checkStmtTree_onNode h)

theorem mkStmtToCallAstWf {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle}
    {fd : MiniRust.LLBC.Reg.FunDecl} {aliasFuel : Nat}
    (c : MiniRust.LLBC.Reg.Call) (dest : MiniRust.LLBC.Reg.Place) (uw : MiniRust.LLBC.Reg.Block)
    (h : stmtBodyAstWf krate bundle fd aliasFuel (.Call c dest uw)) :
    (checkPlaceAstWf krate fd aliasFuel dest = true ∧
     fdPlaceAstWf krate fd aliasFuel dest = true) ∧
    c.args.all (checkOperandAstWf krate fd aliasFuel) = true ∧
    c.args.all (fdOperandAstWf krate fd aliasFuel) = true := by
  have ⟨hd, ha⟩ := (Bool.and_eq_true _ _).mp (checkStmtTree_onNode h)
  refine ⟨(Bool.and_eq_true _ _).mp hd, ?_, ?_⟩
  · rw [List.all_eq_true] at ha ⊢
    exact fun op hop => ((Bool.and_eq_true _ _).mp (ha op hop)).1
  · rw [List.all_eq_true] at ha ⊢
    exact fun op hop => ((Bool.and_eq_true _ _).mp (ha op hop)).2

theorem mkStmtToCallFdAstWf {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle}
    {fd : MiniRust.LLBC.Reg.FunDecl} {aliasFuel : Nat}
    (c : MiniRust.LLBC.Reg.Call) (dest : MiniRust.LLBC.Reg.Place) (uw : MiniRust.LLBC.Reg.Block)
    (h : stmtBodyAstWf krate bundle fd aliasFuel (.Call c dest uw)) :
    fdCallAstWf krate fd aliasFuel c dest = true := by
  have hc := mkStmtToCallAstWf c dest uw h
  exact (Bool.and_eq_true _ _).mpr ⟨hc.1.2, hc.2.2⟩

theorem mkStmtToSwitchOpWf {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle}
    {fd : MiniRust.LLBC.Reg.FunDecl} {aliasFuel : Nat}
    (d : MiniRust.LLBC.Reg.SwitchData) (brs : List MiniRust.LLBC.Reg.Block)
    (h : stmtBodyAstWf krate bundle fd aliasFuel (.Switch d brs)) :
    checkOperandAstWf krate fd aliasFuel d.scrutinee = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (checkStmtTree_onNode h)).1).1

theorem mkStmtToSwitchFdOpWf {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle}
    {fd : MiniRust.LLBC.Reg.FunDecl} {aliasFuel : Nat}
    (d : MiniRust.LLBC.Reg.SwitchData) (brs : List MiniRust.LLBC.Reg.Block)
    (h : stmtBodyAstWf krate bundle fd aliasFuel (.Switch d brs)) :
    fdOperandAstWf krate fd aliasFuel d.scrutinee = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (checkStmtTree_onNode h)).1).2

theorem checkStmtBodyAstWf_switch_enum {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle}
    {fd : MiniRust.LLBC.Reg.FunDecl} {aliasFuel : Nat}
    {d : MiniRust.LLBC.Reg.SwitchData} {brs : List MiniRust.LLBC.Reg.Block}
    {pl : MiniRust.LLBC.Reg.Place}
    (h : stmtBodyAstWf krate bundle fd aliasFuel (.Switch d brs))
    (hscrut : d.scrutinee = .Copy pl)
    (henum : LLBC.isEnumPlaceTy krate.erase pl.ty.erase = true) :
    checkPlaceAstWf krate fd aliasFuel pl = true ∧
    fdPlaceAstWf krate fd aliasFuel pl = true ∧
    checkRvalAstWf krate fd aliasFuel (.Discriminant pl) (.Scalar (.Integer (.Signed .I128))) = true ∧
    ∃ ptId, LLBC.TyLowers krate.erase 8 bundle pl.ty.erase ptId := by
  have hmid := ((Bool.and_eq_true _ _).mp (checkStmtTree_onNode h)).2
  rw [hscrut] at hmid
  simp only [henum, ↓reduceIte, checkPlaceAndFdAstWf, Bool.and_eq_true] at hmid
  obtain ⟨ptId, hpt⟩ := Option.isSome_iff_exists.mp hmid.2
  exact ⟨hmid.1.1.1, hmid.1.1.2, hmid.1.2, ptId, findLoweredPolyTyId?_lowers hpt⟩

theorem stmtPredClosed_and {P Q : MiniRust.LLBC.Reg.Statement → Prop}
    (hP : StmtPredClosed P) (hQ : StmtPredClosed Q) :
    StmtPredClosed (fun s => P s ∧ Q s) :=
  ⟨fun b ⟨hp, hq⟩ s hs => ⟨hP.1 b hp s hs, hQ.1 b hq s hs⟩,
   fun d brs ⟨hp, hq⟩ b hb s hs => ⟨hP.2 d brs hp b hb s hs, hQ.2 d brs hq b hb s hs⟩⟩

def checkCopySwitchIsEnumNode (krate : MiniRust.LLBC.Reg.Crate) : MiniRust.LLBC.Reg.Statement → Bool
  | .Switch data _ => match data.scrutinee with | .Copy pl => LLBC.isEnumPlaceTy krate.erase pl.ty.erase | _ => true
  | _ => true

/-- Computable recursive check certifying every `.Switch` with `.Copy pl` scrutinee is an enum
    switch (holds on enum switches and all `.Move` / `.Const` bool or integer switches). -/
def checkAllCopySwitchesAreEnumsStmt (krate : MiniRust.LLBC.Reg.Crate) : MiniRust.LLBC.Reg.Statement → Bool :=
  checkStmtTree (checkCopySwitchIsEnumNode krate)

def checkAllCopySwitchesAreEnumsStmts (krate : MiniRust.LLBC.Reg.Crate) : List MiniRust.LLBC.Reg.Statement → Bool :=
  checkStmtsTree (checkCopySwitchIsEnumNode krate)

def checkAllCopySwitchesAreEnumsFun (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl) : Bool :=
  match fd.body with | some sb => checkAllCopySwitchesAreEnumsStmts krate sb.body.statements | none => true

theorem checkAllCopySwitchesAreEnumsStmts_mem {krate : MiniRust.LLBC.Reg.Crate}
    {ss : List MiniRust.LLBC.Reg.Statement}
    (h : checkAllCopySwitchesAreEnumsStmts krate ss = true) :
    ∀ s ∈ ss, checkAllCopySwitchesAreEnumsStmt krate s = true :=
  checkStmtsTree_mem h

theorem checkAllCopySwitchesAreEnumsClosed (krate : MiniRust.LLBC.Reg.Crate) :
    StmtPredClosed (fun s => checkAllCopySwitchesAreEnumsStmt krate s = true) :=
  checkStmtTree_closed _

def checkNoEnumCopySwitchNode (krate : MiniRust.LLBC.Reg.Crate) : MiniRust.LLBC.Reg.Statement → Bool
  | .Switch data _ => match data.scrutinee with | .Copy pl => !LLBC.isEnumPlaceTy krate.erase pl.ty.erase | _ => true
  | _ => true

/-- Computable recursive check certifying no `.Switch` in the statement tree has an enum `.Copy pl`
    scrutinee (discharging `EnumSwitchSymFocusHyp` with zero runtime hypotheses). -/
def checkNoEnumCopySwitchesStmt (krate : MiniRust.LLBC.Reg.Crate) : MiniRust.LLBC.Reg.Statement → Bool :=
  checkStmtTree (checkNoEnumCopySwitchNode krate)

def checkNoEnumCopySwitchesStmts (krate : MiniRust.LLBC.Reg.Crate) : List MiniRust.LLBC.Reg.Statement → Bool :=
  checkStmtsTree (checkNoEnumCopySwitchNode krate)

def checkNoEnumCopySwitchesFun (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl) : Bool :=
  match fd.body with | some sb => checkNoEnumCopySwitchesStmts krate sb.body.statements | none => true

theorem checkNoEnumCopySwitchesStmts_mem {krate : MiniRust.LLBC.Reg.Crate}
    {ss : List MiniRust.LLBC.Reg.Statement}
    (h : checkNoEnumCopySwitchesStmts krate ss = true) :
    ∀ s ∈ ss, checkNoEnumCopySwitchesStmt krate s = true :=
  checkStmtsTree_mem h

theorem checkNoEnumCopySwitchesClosed (krate : MiniRust.LLBC.Reg.Crate) :
    StmtPredClosed (fun s => checkNoEnumCopySwitchesStmt krate s = true) :=
  checkStmtTree_closed _

/-- Inductive sub-statement membership inside a list of root statements (closed under `.Loop`
    and `.Switch` branches), scoping `stmtWf` strictly to statements occurring in `fd.body`
    (`[P1-B118-2]`). -/
inductive StmtInRoots (roots : List MiniRust.LLBC.Reg.Statement) : MiniRust.LLBC.Reg.Statement → Prop where
  | root {s : MiniRust.LLBC.Reg.Statement} (hm : s ∈ roots) : StmtInRoots roots s
  | loopBody {b : MiniRust.LLBC.Reg.Block} {s : MiniRust.LLBC.Reg.Statement}
      (hl : StmtInRoots roots (.Loop b)) (hs : s ∈ b.statements) : StmtInRoots roots s
  | switchArm {d : MiniRust.LLBC.Reg.SwitchData} {brs : List MiniRust.LLBC.Reg.Block}
      {b : MiniRust.LLBC.Reg.Block} {s : MiniRust.LLBC.Reg.Statement}
      (hsw : StmtInRoots roots (.Switch d brs)) (hb : b ∈ brs) (hs : s ∈ b.statements) :
      StmtInRoots roots s

def stmtInFunBody (fd : MiniRust.LLBC.Reg.FunDecl) (s : MiniRust.LLBC.Reg.Statement) : Prop :=
  match fd.body with
  | some sb => StmtInRoots sb.body.statements s
  | none => False

theorem stmtInFunBody_closed (fd : MiniRust.LLBC.Reg.FunDecl) :
    StmtPredClosed (stmtInFunBody fd) := by
  refine ⟨fun b hl s hs => ?_, fun d brs hsw b hb s hs => ?_⟩
  · cases hbody : fd.body with
    | none => simp [stmtInFunBody, hbody] at hl
    | some sb => simp only [stmtInFunBody, hbody] at hl ⊢; exact .loopBody hl hs
  · cases hbody : fd.body with
    | none => simp [stmtInFunBody, hbody] at hsw
    | some sb => simp only [stmtInFunBody, hbody] at hsw ⊢; exact .switchArm hsw hb hs

/-- Function-scoped `stmtWf` predicate (`[P1-B118-2]`): `s` is a sub-statement of `fd.body`
    and passes `stmtBodyAstWf krate bundle fd aliasFuel`. -/
def stmtBodyAstWfInFun (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle)
    (aliasFuel : Nat) (fd : MiniRust.LLBC.Reg.FunDecl) : MiniRust.LLBC.Reg.Statement → Prop :=
  fun s => stmtBodyAstWf krate bundle fd aliasFuel s ∧ stmtInFunBody fd s

theorem mkStmtWfInFunClosed (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle)
    (aliasFuel : Nat) (fd : MiniRust.LLBC.Reg.FunDecl) :
    StmtPredClosed (stmtBodyAstWfInFun krate bundle aliasFuel fd) :=
  stmtPredClosed_and (mkStmtWfClosed krate bundle fd aliasFuel) (stmtInFunBody_closed fd)

/-- Combined `stmtWf` predicate for functions whose `.Copy` switch scrutinees are all enums. -/
def stmtBodyAstWfAllCopyEnums (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle)
    (fd : MiniRust.LLBC.Reg.FunDecl) (aliasFuel : Nat) : MiniRust.LLBC.Reg.Statement → Prop :=
  fun s => stmtBodyAstWf krate bundle fd aliasFuel s ∧ checkAllCopySwitchesAreEnumsStmt krate s = true

theorem mkStmtWfAllCopyEnumsClosed (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle)
    (fd : MiniRust.LLBC.Reg.FunDecl) (aliasFuel : Nat) :
    StmtPredClosed (stmtBodyAstWfAllCopyEnums krate bundle fd aliasFuel) :=
  stmtPredClosed_and (mkStmtWfClosed krate bundle fd aliasFuel) (checkAllCopySwitchesAreEnumsClosed krate)

/-- Combined `stmtWf` predicate for functions without `.Copy` switches (`hswitch_enum_ty` and
    `enumSymFocus` hold with zero runtime assumptions). -/
def stmtBodyAstWfNoEnumSwitches (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle)
    (fd : MiniRust.LLBC.Reg.FunDecl) (aliasFuel : Nat) : MiniRust.LLBC.Reg.Statement → Prop :=
  fun s =>
    (stmtBodyAstWf krate bundle fd aliasFuel s ∧ checkAllCopySwitchesAreEnumsStmt krate s = true) ∧
    checkNoEnumCopySwitchesStmt krate s = true

theorem mkStmtWfNoEnumSwitchesClosed (krate : MiniRust.LLBC.Reg.Crate) (bundle : PolyBundle)
    (fd : MiniRust.LLBC.Reg.FunDecl) (aliasFuel : Nat) :
    StmtPredClosed (stmtBodyAstWfNoEnumSwitches krate bundle fd aliasFuel) :=
  stmtPredClosed_and (mkStmtWfAllCopyEnumsClosed krate bundle fd aliasFuel)
    (checkNoEnumCopySwitchesClosed krate)

end ComputableStmtBodyAstWf

/-! ## Section 3: `hdropArg`, `hrelStaticOk`, `hnbox_oracle`, & `DropLoweringAlignHyp` -/

section DropStateRelAndOracleInputs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Concrete `BodySoundLinkInputs.hdropArg` discharger for Mode-1 / Mode-2 functions (`sc.dropRoot? = none`). -/
theorem mkDropRootArgWf_none {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (ac : AstFunCtx T GF pc SemCtx.empty)
    (hnone : sc.dropRoot? = none) :
    ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty := by
  intro cfg hsome
  rw [hnone] at hsome
  cases hsome

/-- Concrete `BodySoundLinkInputs.hdropArg` discharger for `drop_glue` (`sc.dropRoot? = some cfg₀`). -/
theorem mkDropRootArgWf_some {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd} {ac : AstFunCtx T GF pc SemCtx.empty}
    (cfg₀ : DropGlueRootSlotCfg sc.env)
    (hdropRoot : sc.dropRoot? = some cfg₀)
    (harg1 : 1 ≤ ac.sb.argCount)
    (hloc1 : ∃ τ₁, sc.localTy? 1 = some τ₁)
    (hmfn1 : ac.mfn.locals.get ⟨mkName 1⟩ = some (.Ptr (.Raw cfg₀.ptrMk))) :
    ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty := by
  intro cfg hsome
  rw [hdropRoot] at hsome
  injection hsome with hcfg; subst hcfg
  exact ⟨harg1, hloc1, by rwa [cfg₀.hraw_ty]⟩

/-- Direct `BodySoundLinkInputs.hdropArg` constructor from `CharonFunStaticWf` and `DropGlueEntryInit`. -/
theorem mkDropRootArgWf_of_entryInit {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd} {ac : AstFunCtx T GF pc SemCtx.empty}
    {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal} {Ω₀ : SymState}
    {H : HiTyRel T GF Eff pc} {mk : PointerMetaKind} {p : MrPlace} {a : H.HiTy}
    (hwf : CharonFunStaticWf sc ac)
    (init : DropGlueEntryInit sc ty ptrLoan v_init Ω₀ H mk p a)
    (hloc1 : ∃ τ₁, sc.localTy? 1 = some τ₁)
    (hmfn1 : ac.mfn.locals.get ⟨mkName 1⟩ = some (.Ptr (.Raw mk))) :
    ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty := by
  have harg1 : 1 ≤ ac.sb.argCount := by
    rw [← hwf.hargCount, init.hargGt1]; exact Nat.le_refl 1
  exact mkDropRootArgWf_some init.cfg init.hdropRoot harg1 hloc1 (by rwa [init.hcfg_mk])

/-- Concrete `BodySoundLinkInputs.hrelStaticOk` discharger from `CharonFunStaticWf` + `InstCtxDeinitOk`. -/
theorem mkStateRelStaticSideOk {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd} {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hdropLoanExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans) :
    StateRelStaticSideOk sc where
  hFuel := hwf.hFuel
  hDeinit := hDeinit
  hdropLoanExt := hdropLoanExt
  hlocalCompat x τ_x pty _ hty hpty := by
    rcases hwf.localInfo x τ_x hty with ⟨pty', _, _, _, hpty', _, hcompat, _, _, _, _, _⟩
    have hpty_eq : pty' = pty := Option.some.inj (hpty'.symm.trans hpty)
    subst hpty_eq
    simpa [SymPolyTyCompat, hwf.hκ] using hcompat

/-- Unconditional `StateRelStaticSideOk` for monomorphic Mode-1 / Mode-2 functions (`tyArgs = []`,
    `traitArgs = []`, `dropRoot? = none`). -/
theorem mkStateRelStaticSideOk_mono {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd} {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hty : ac.κ.tyArgs = []) (htr : ac.κ.traitArgs = [])
    (hnone : sc.dropRoot? = none) :
    StateRelStaticSideOk sc :=
  mkStateRelStaticSideOk hwf
    (InstCtxDeinitOk.empty sc.env.hκ.toInstCtx (by rw [hwf.hκ, hty]) (by rw [hwf.hκ, htr]))
    (fun cfg hsome => by rw [hnone] at hsome; cases hsome)

/-- Direct `StateRelStaticSideOk` for `CrateDropGlueCert` from `CharonFunStaticWf`,
    `InstCtxDeinitOk`, and `DropGlueEntryInit`. -/
theorem mkStateRelStaticSideOk_of_entryInit {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd} {ac : AstFunCtx T GF pc SemCtx.empty}
    {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal} {Ω₀ : SymState}
    {H : HiTyRel T GF Eff pc} {mk : PointerMetaKind} {p : MrPlace} {a : H.HiTy}
    (hwf : CharonFunStaticWf sc ac)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (init : DropGlueEntryInit sc ty ptrLoan v_init Ω₀ H mk p a) :
    StateRelStaticSideOk sc :=
  mkStateRelStaticSideOk hwf hDeinit fun cfg hsome => by
    rw [init.hdropRoot] at hsome
    injection hsome with hcfg; subst hcfg
    rw [init.hext, init.hcfg_loan]
    exact .head _

/-- Generic `BodySoundLinkInputs.hnbox_oracle` discharger for any `CallSpecOracle` explicitly
    filtering out `isShallowBoxDropCall` (such as `mkCrateCalleeSpecTableWithMode2`). -/
theorem mkNotShallowBoxDropOfOracle_guarded
    {krate : MiniRust.LLBC.Reg.Crate} {fd : MiniRust.LLBC.Reg.FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {oracle : CallSpecOracle Eff krate ctx}
    (hguard : ∀ fnOp, isShallowBoxDropCall krate fnOp = true → oracle fnOp = none)
    (fnOp : FnOperand) (entry : CallSpecEntry Eff krate ctx)
    (h : oracle fnOp = some entry) :
    isShallowBoxDropCall krate fnOp = false := by
  cases hsb : isShallowBoxDropCall krate fnOp with
  | false => rfl
  | true =>
    rw [hguard fnOp hsb] at h
    cases h

/-- Concrete `BodySoundLinkInputs.hnbox_oracle` discharger for `CompileCrateCore.mkCrateCalleeSpecTable`. -/
theorem mkNotShallowBoxDropOfOracle_std
    {krate : MiniRust.LLBC.Reg.Crate} {fd_caller : MiniRust.LLBC.Reg.FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {opaqueFuns : List FunDeclId}
    {isNoopDrop : MiniRust.LLBC.Reg.FnPtr → SymTy → Bool}
    {dropItree : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle},
      MiniRust.LLBC.Reg.FnPtr → (τ : SymTy) →
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller).carrier τ →
      _root_.ITree.ITree (termE ⊕ₑ Eff) Unit}
    {externCallOracle : ∀ {fd : MiniRust.LLBC.Reg.FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx}
    {models : List (_root_.Aeneas.Elab.CrateCalleeModel Eff krate adtMap aliasFuel)}
    {tyCarriers constVals layouts dicts adtCodec copyOracle}
    (hextern_nbox :
      ∀ (fnOp : FnOperand) (e_ext : CallSpecEntry Eff krate
        ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
          PolyTyCtx Eff krate fd_caller)),
        externCallOracle _ fnOp = some e_ext →
        isShallowBoxDropCall krate fnOp = false)
    (hmodels_nbox :
      ∀ m ∈ models, ∀ fg,
        isShallowBoxDropCall krate (.Regular { kind := .Fun m.fid, generics := fg }) = false)
    (fnOp : FnOperand)
    (entry : CallSpecEntry Eff krate
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller))
    (horacle :
      (_root_.Aeneas.Elab.mkCrateCalleeSpecTable krate fd_caller adtMap aliasFuel opaqueFuns isNoopDrop dropItree
        externCallOracle models).callOracle
        (tyCarriers := tyCarriers) (constVals := constVals) (layouts := layouts)
        (dicts := dicts) (adtCodec := adtCodec) (copyOracle := copyOracle) fnOp = some entry) :
    isShallowBoxDropCall krate fnOp = false := by
  dsimp only [_root_.Aeneas.Elab.mkCrateCalleeSpecTable] at horacle
  cases hsb : isShallowBoxDropCall krate fnOp with
  | false => rfl
  | true =>
    cases fnOp with
    | Regular fp =>
      rcases fp with ⟨fk, fg⟩
      cases fk with
      | Fun fid =>
        by_cases hop : opaqueFuns.contains fid = true
        · simp only [hop, ↓reduceIte] at horacle
          exact absurd (hextern_nbox _ entry horacle) (by simp [hsb])
        · simp only [hop, Bool.false_eq_true, ↓reduceIte] at horacle
          cases hres : _root_.Aeneas.Elab.cccInstIntraCallee? krate aliasFuel fd_caller opaqueFuns
              (models.map (·.fid)) (.Regular { kind := .Fun fid, generics := fg }) with
          | none =>
            split at horacle
            · cases horacle
            · rename_i r hr; rw [hres] at hr; cases hr
          | some res =>
            unfold _root_.Aeneas.Elab.cccInstIntraCallee? at hres
            dsimp only at hres
            cases hav : (models.map (·.fid)).contains fid with
            | false =>
              rw [hav] at hres; simp at hres
            | true =>
              obtain ⟨m, hm, hfid⟩ := List.mem_map.mp (List.contains_iff_mem.mp hav)
              subst hfid
              exact absurd (hmodels_nbox m hm fg) (by simp [hsb])
      | _ => exact absurd (hextern_nbox _ entry horacle) (by simp [hsb])
    | _ => exact absurd (hextern_nbox _ entry horacle) (by simp [hsb])

/-- Pure kernel proof that `isNoopDestructFnPtr fnPtr = true` + `FnPtrLowers` forces
    `resolvedCallee = .noopDestruct` and `dropCalleeNeedsDropTotal? = .ok false`. -/
theorem noopDestructFnPtr_dropCalleeNeedsDrop_false
    {krate : _root_.MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle}
    {monoEnv : MonoEnv} {fnPtr : _root_.MiniRust.LLBC.FnPtr}
    {callee : PolyCallee} {resolvedCallee : ResolvedCallee}
    (hnoop : LLBC.isNoopDestructFnPtr fnPtr = true)
    (hlow : LLBC.FnPtrLowers krate ptrSize bundle fnPtr callee)
    (hres : MiniRust.Poly.resolveCalleeFull? T bundle monoEnv callee = .ok resolvedCallee) :
    resolvedCallee = .noopDestruct ∧
    MiniRust.Poly.dropCalleeNeedsDrop? T bundle monoEnv callee resolvedCallee = .ok false ∧
    LLBC.dropCalleeNeedsDropTotal? T bundle monoEnv callee resolvedCallee = .ok false := by
  unfold LLBC.isNoopDestructFnPtr at hnoop
  rcases fnPtr with ⟨fk, fg⟩
  cases fk with
  | Trait tr mid =>
    rcases tr with ⟨trKind, trDeclId, trGen⟩
    cases trKind with
    | BuiltinOrAuto isNoop parents assocs isBuiltinClone =>
      cases isNoop with
      | false => cases hnoop
      | true =>
        unfold LLBC.FnPtrLowers LLBC.checkFnPtrLowers at hlow
        cases callee with
        | Trait trId pmid tArgs cArgs trArgs selfTy? =>
          dsimp only at hlow
          simp only [Bool.and_eq_true] at hlow
          have htrLow : LLBC.checkTraitRefLowers krate ptrSize bundle
              { kind := .BuiltinOrAuto true parents assocs isBuiltinClone,
                traitDeclId := trDeclId, traitGenerics := trGen } trId = true :=
            hlow.1.1.1.1.2
          unfold LLBC.checkTraitRefLowers at htrLow
          rw [LLBC.checkTraitRefLowersAux.eq_def] at htrLow
          dsimp only at htrLow
          cases hdef : bundle.traitRefs[trId]? with
          | none => rw [hdef] at htrLow; cases htrLow
          | some pdef =>
            rw [hdef] at htrLow; dsimp only at htrLow
            cases pdef with
            | BuiltinOrAuto ptid pisNoop pIds aIds pointeeSelfTy? pisCopyClone =>
              dsimp only at htrLow
              simp only [Bool.and_eq_true, beq_iff_eq] at htrLow
              have hpis : pisNoop = true := htrLow.1.1.1.1.2.symm
              subst hpis
              have hlt : trId < bundle.traitRefs.size := (Array.getElem?_eq_some_iff.mp hdef).1
              have hgetTr : MiniRust.Poly.getTraitRefDef? bundle trId =
                  .ok (.BuiltinOrAuto ptid true pIds aIds pointeeSelfTy? pisCopyClone) := by
                unfold MiniRust.Poly.getTraitRefDef?
                rw [dite_eq_left_of_eq_true (eq_true hlt)]
                have heq : bundle.traitRefs[trId] =
                    .BuiltinOrAuto ptid true pIds aIds pointeeSelfTy? pisCopyClone :=
                  Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hdef)
                rw [heq]; rfl
              unfold MiniRust.Poly.resolveCalleeFull? at hres
              dsimp only at hres
              rw [MiniRust.Poly.resolveTraitRef?.eq_def] at hres
              dsimp only [Bind.bind, Except.bind] at hres
              rw [hgetTr] at hres
              dsimp only [↓reduceIte, Pure.pure, Except.pure] at hres
              injection hres with hrc
              subst hrc
              exact ⟨rfl, rfl, rfl⟩
            | _ => cases htrLow
        | _ => cases hlow
    | _ => cases hnoop
  | _ => cases hnoop

/-- Every function registered in `env.prog.functions` has a valid injective `FnPtrDomValid` entry
    in `env.fn_ptrs`. -/
def GlobalFnPtrsDomValid (env : GlobalEnv (BasicMem T)) : Prop :=
  ∀ fnName fn, env.prog.functions.get fnName = some fn →
    ∃ fnPtrVal, FnPtrDomValid env fnName fnPtrVal

theorem fnDom_of_globalFnPtrsValid
    {krate : _root_.MiniRust.LLBC.Crate} {ptrSize : Nat}
    {tbl : MonoTables} {monoEnv : MonoEnv}
    (hdom : GlobalFnPtrsDomValid pc.env)
    (fnPtr : MiniRust.LLBC.Reg.FnPtr) (callee : PolyCallee) (fnName : FnName)
    (_hlow : LLBC.FnPtrLowers krate ptrSize pc.bundle fnPtr.erase callee)
    (hci : LLBC.Poly.CalleeInst T pc.bundle pc.env.prog tbl monoEnv callee (some fnName)) :
    ∃ fnPtrVal, FnPtrDomValid pc.env fnName fnPtrVal := by
  obtain ⟨fn, hfn⟩ := calleeInst_some_fn hci
  exact hdom fnName fn hfn

/-- Computable check that a lowered `PolyCallee` refers to a builtin noop `Destruct` trait ref. -/
def checkPolyCalleeBuiltinNoop (bundle : PolyBundle) (callee : PolyCallee) : Bool :=
  match callee with
  | .Trait trId _ _ _ _ _ =>
    match bundle.traitRefs[trId]? with
    | some (.BuiltinOrAuto _ true _ _ _ _) => true
    | _ => false
  | _ => false

/-- Computable check (`by decide` on `pf`) that every `.Drop` terminator in `pf.blocks` uses a
    builtin noop `Destruct` callee. -/
def checkPfAllDropsBuiltinNoop (bundle : PolyBundle) (pf : PolyFunction) : Bool :=
  pf.blocks.all fun (_, blk) =>
    match blk.terminator with
    | .Drop _ _ callee _ _ _ _ _ => checkPolyCalleeBuiltinNoop bundle callee
    | _ => true

theorem isNoopDestructFnPtr_of_builtinCallee
    {krate : _root_.MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle}
    {fnPtr : _root_.MiniRust.LLBC.FnPtr} {callee : PolyCallee}
    (hcal : checkPolyCalleeBuiltinNoop bundle callee = true)
    (hlow : LLBC.FnPtrLowers krate ptrSize bundle fnPtr callee) :
    LLBC.isNoopDestructFnPtr fnPtr = true := by
  unfold checkPolyCalleeBuiltinNoop at hcal
  cases callee with
  | Trait trId pmid tArgs cArgs trArgs selfTy? =>
    dsimp only at hcal
    cases hdef : bundle.traitRefs[trId]? with
    | none => rw [hdef] at hcal; cases hcal
    | some pdef =>
      rw [hdef] at hcal
      cases pdef with
      | BuiltinOrAuto ptid pisNoop pIds aIds pointeeSelfTy? pisCopyClone =>
        cases pisNoop with
        | false => cases hcal
        | true =>
          unfold LLBC.FnPtrLowers LLBC.checkFnPtrLowers at hlow
          rcases fnPtr with ⟨fk, fg⟩
          cases fk with
          | Trait tr mid =>
            dsimp only at hlow
            simp only [Bool.and_eq_true] at hlow
            have htrLow := hlow.1.1.1.1.2
            unfold LLBC.checkTraitRefLowers at htrLow
            rw [LLBC.checkTraitRefLowersAux.eq_def] at htrLow
            dsimp only at htrLow
            rw [hdef] at htrLow
            rcases tr with ⟨trKind, trDeclId, trGen⟩
            dsimp only at htrLow
            cases trKind with
            | BuiltinOrAuto isNoop parents assocs isBuiltinClone =>
              dsimp only at htrLow
              simp only [Bool.and_eq_true, beq_iff_eq] at htrLow
              have his : isNoop = true := htrLow.1.1.1.1.2
              subst his
              rfl
            | _ => cases htrLow
          | _ => cases hlow
      | _ => cases hcal
  | _ => cases hcal

theorem dropPreciseInPf_isNoopDestructFnPtr
    {krate : _root_.MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle} {pf : PolyFunction}
    {pl : _root_.MiniRust.LLBC.Place} {fnPtr : _root_.MiniRust.LLBC.FnPtr}
    (hpf : checkPfAllDropsBuiltinNoop bundle pf = true)
    (hprec : DropPreciseInPf krate ptrSize bundle pf pl fnPtr) :
    LLBC.isNoopDestructFnPtr fnPtr = true := by
  obtain ⟨curBb, fullSs, expectedKind, mPlace, pt, callee, nextOut, uwOpt, packAlign?, packedSub?,
    hblk, _, _, hfn⟩ := hprec
  unfold LLBC.lookupBlock? at hblk
  obtain ⟨⟨bid, blk⟩, hfind, hblk_eq⟩ := Option.map_eq_some_iff.mp hblk
  dsimp only at hblk_eq
  subst hblk_eq
  have hmem := List.mem_of_find?_eq_some hfind
  have hcal : checkPolyCalleeBuiltinNoop bundle callee = true := by
    have hall := List.all_eq_true.mp hpf (bid, _) hmem
    simpa using hall
  exact isNoopDestructFnPtr_of_builtinCallee hcal hfn

/-- Zero-extra-assumption `DropLoweringAlignHyp` constructor for any function `ac.pf` whose `.Drop`
    terminators are all builtin noop destructors (`checkPfAllDropsBuiltinNoop pc.bundle ac.pf = true`,
    decidable `by decide`). -/
theorem mkDropLoweringAlignHyp_of_pfBuiltinNoop
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc sem)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hdom : GlobalFnPtrsDomValid pc.env)
    (hcondNoop : ∀ (fnPtr : MiniRust.LLBC.Reg.FnPtr) ty,
      LLBC.isNoopDestructFnPtr fnPtr.erase = true →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = true)
    (hpfNoop : checkPfAllDropsBuiltinNoop pc.bundle ac.pf = true) :
    DropLoweringAlignHyp sc ac tbl TermPost hvalid fnEnv callees hcallees where
  fn_dom := fnDom_of_globalFnPtrsValid hdom
  cond_noop := hcondNoop
  nonNoop_noBorrows _ fnPtr ty hprec _ hfalse := by
    have his := hcondNoop fnPtr ty (dropPreciseInPf_isNoopDestructFnPtr hpfNoop hprec)
    rw [his] at hfalse; cases hfalse
  noop_align _ fnPtr ty _ _ hprec _ hfalse _ _ _ := by
    have his := hcondNoop fnPtr ty (dropPreciseInPf_isNoopDestructFnPtr hpfNoop hprec)
    rw [his] at hfalse; cases hfalse
  glue_align _ fnPtr ty _ hprec _ _ hfalse := by
    have his := hcondNoop fnPtr ty (dropPreciseInPf_isNoopDestructFnPtr hpfNoop hprec)
    rw [his] at hfalse; cases hfalse
  needs_contra _ fnPtr _ hprec _ _ callee resolvedCallee hlow hres := by
    have hfalse := (noopDestructFnPtr_dropCalleeNeedsDrop_false
      (dropPreciseInPf_isNoopDestructFnPtr hpfNoop hprec) hlow hres).2.2
    rw [hfalse]; intro h; cases h

/-- Concrete `DropLoweringAlignHyp` constructor for crates/instantiations where all lowered `.Drop`
    callees in `ac.pf` are noop destructors (`isNoopDrop = fun _ _ => true`). -/
theorem mkDropLoweringAlignHyp_allNoopBundle
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc sem)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hdom : GlobalFnPtrsDomValid pc.env)
    (hisNoop : ∀ fnPtr ty,
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = true)
    (hnoGlueInPf : ∀ (pl : MiniRust.LLBC.Reg.Place) (fnPtr : MiniRust.LLBC.Reg.FnPtr) callee resolvedCallee,
      DropPreciseInPf ac.krate ac.ptrSize pc.bundle ac.pf pl.erase fnPtr.erase →
      LLBC.FnPtrLowers ac.krate ac.ptrSize pc.bundle fnPtr.erase callee →
      resolveCalleeFull? T pc.bundle ac.κ.monoEnv callee = .ok resolvedCallee →
      dropCalleeNeedsDropTotal? T pc.bundle ac.κ.monoEnv callee resolvedCallee ≠ .ok true) :
    DropLoweringAlignHyp sc ac tbl TermPost hvalid fnEnv callees hcallees where
  fn_dom := fnDom_of_globalFnPtrsValid hdom
  cond_noop fnPtr ty _ := hisNoop fnPtr ty
  nonNoop_noBorrows _ fnPtr ty _ _ hfalse := by rw [hisNoop fnPtr ty] at hfalse; cases hfalse
  noop_align _ fnPtr ty _ _ _ _ hfalse _ _ _ := by rw [hisNoop fnPtr ty] at hfalse; cases hfalse
  glue_align _ fnPtr ty _ _ _ _ hfalse := by rw [hisNoop fnPtr ty] at hfalse; cases hfalse
  needs_contra pl fnPtr _ hprec _ _ callee resolvedCallee hlow hres :=
    hnoGlueInPf pl fnPtr callee resolvedCallee hprec hlow hres

/-- General crate-level non-noop drop specification bundle for `mkDropLoweringAlignHyp`. -/
structure CrateDropSpecsAlign
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem)
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees) : Prop where
  fnPtrsDom : GlobalFnPtrsDomValid pc.env
  cond_noop :
    ∀ (fnPtr : MiniRust.LLBC.Reg.FnPtr) (ty : SymTy),
      LLBC.isNoopDestructFnPtr fnPtr.erase = true →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = true
  nonNoop_noBorrows :
    ∀ (pl : MiniRust.LLBC.Reg.Place) (fnPtr : MiniRust.LLBC.Reg.FnPtr) (ty : SymTy),
      DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase →
      placeSymTy? krate sc.ctx.aliasFuel pl = some ty →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = false →
      ty.hasBorrows = false ∧ ∃ H : HiTyRel T GF Eff pc, sc.env.resolve? ty = some H
  noop_align :
    ∀ (pl : MiniRust.LLBC.Reg.Place) (fnPtr : MiniRust.LLBC.Reg.FnPtr) (ty : SymTy) callee resolvedCallee,
      DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase →
      placeSymTy? krate sc.ctx.aliasFuel pl = some ty →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = false →
      LLBC.FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
      resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
      dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok false →
      hcallees.dropNoopResolvesTo fnPtr ty
  glue_align :
    ∀ (pl : MiniRust.LLBC.Reg.Place) (fnPtr : MiniRust.LLBC.Reg.FnPtr) (ty : SymTy)
      (H : HiTyRel T GF Eff pc),
      DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase →
      placeSymTy? krate sc.ctx.aliasFuel pl = some ty →
      sc.env.resolve? ty = some H →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = false →
      ∃ (mk₀ : PointerMetaKind),
        ∀ callee resolvedCallee pt fnName callee_fn mk,
          LLBC.FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
          resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
          dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok true →
          LLBC.TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase pt →
          LLBC.Poly.CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
          pc.env.prog.functions.get fnName = some callee_fn →
          resolveMetaKind? T pc.bundle ctx.κ.monoEnv pt = .ok mk →
          mk = mk₀ ∧
          hcallees.dropCalleeResolvesTo fnPtr ty fnName mk₀ ∧
          Function.Wf T callee_fn pc.env.prog ∧
          Function.localsValidSize T callee_fn = true ∧
          callee_fn.calling_convention = .Rust ∧
          callee_fn.locals.get callee_fn.ret = some MiniRust.unitTy ∧
          (∃ loc, callee_fn.args = [loc] ∧
            ∃ aty, callee_fn.locals.get loc = some aty ∧
              checkAbiCompatibility (.Ptr (.Raw mk₀)) aty = .ret true ∧
              (.Ptr (.Raw mk₀) : _root_.MiniRust.Ty).Wf T pc.env.prog)
  nonBuiltinNoop_contra :
    ∀ (pl : MiniRust.LLBC.Reg.Place) (fnPtr : MiniRust.LLBC.Reg.FnPtr) (ty : SymTy),
      DropPreciseInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf pl.erase fnPtr.erase →
      placeSymTy? krate sc.ctx.aliasFuel pl = some ty →
      LLBC.isNoopDestructFnPtr fnPtr.erase = false →
      (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)).isNoopDrop fnPtr ty = true →
      ∀ callee resolvedCallee,
        LLBC.FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee →
        resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee →
        dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee ≠ .ok true

/-- General constructor of `DropLoweringAlignHyp`, discharging `fn_dom` via `calleeInst_some_fn`
    and the builtin-noop branch of `needs_contra` via `noopDestructFnPtr_dropCalleeNeedsDrop_false`. -/
theorem mkDropLoweringAlignHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc sem}
    {tbl : MonoTables} {TermPost : TerminationInfo → IProp GF}
    {hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env}
    {fnEnv : CrateFnEnv T GF Eff pc krate}
    {callees : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees}
    (dspec : CrateDropSpecsAlign sc ac tbl TermPost hvalid fnEnv callees hcallees) :
    DropLoweringAlignHyp sc ac tbl TermPost hvalid fnEnv callees hcallees where
  fn_dom := fnDom_of_globalFnPtrsValid dspec.fnPtrsDom
  cond_noop := dspec.cond_noop
  nonNoop_noBorrows := dspec.nonNoop_noBorrows
  noop_align := dspec.noop_align
  glue_align := dspec.glue_align
  needs_contra pl fnPtr ty hprec hty hisNoop callee resolvedCallee hlow hres := by
    cases hbuiltin : LLBC.isNoopDestructFnPtr fnPtr.erase with
    | true =>
      have hfalse := (noopDestructFnPtr_dropCalleeNeedsDrop_false hbuiltin hlow hres).2.2
      rw [hfalse]
      intro h; cases h
    | false =>
      exact dspec.nonBuiltinNoop_contra pl fnPtr ty hprec hty hbuiltin hisNoop callee resolvedCallee hlow hres

end DropStateRelAndOracleInputs

/-! ## Section 4: Enum Switch Place-Typing, Monomorphized Lowering, & Discriminant Focus -/

section EnumSwitchAndFocus

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Extract `StateWF` from `CharonSimInv` via `CharonSimInvPending_nil_iff` +
    `CharonSimInvPending_stateWF` without unfolding `CharonStateInterpBody`. -/
theorem charonSimInv_stateWF
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF}
    {fr : StackFrame (BasicMem T)} {Ω : SymState}
    {env_exec : SymExecEnv sc.ctx} {extPinHook : CharonExtPinHook T GF sc} :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ ∗
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook := by
  iintro Hsim
  ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extPinHook).mpr $$ Hsim
  icases CharonSimInvPending_stateWF $$ HsimP with ⟨%hwfP, HsimP'⟩
  ihave Hsim' := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extPinHook).mp $$ HsimP'
  isplitr
  · ipureintro; exact StateWFWithPending.nil_iff.mp hwfP
  · iexact Hsim'

private theorem bsii_getTypeDecl?_erase_eq (krate : MiniRust.LLBC.Reg.Crate) (id : TypeDeclId) :
    LLBC.getTypeDecl? krate.erase id = ((krate.typeDecls[id]?).join).map TypeDecl.erase := by
  simp only [LLBC.getTypeDecl?, Crate.erase, Array.getElem?_toList, List.getElem?_map]
  cases krate.typeDecls[id]? <;> simp

/-- Unpack `checkRvalAstWf krate fd aliasFuel (.Discriminant pl) destTy = true` into its enum ADT
    components. -/
theorem checkRvalAstWf_discriminant_inv {krate : MiniRust.LLBC.Reg.Crate}
    {fd : MiniRust.LLBC.Reg.FunDecl} {aliasFuel : Nat}
    {pl : MiniRust.LLBC.Reg.Place} {destTy : MiniRust.LLBC.Reg.Ty}
    (h : checkRvalAstWf krate fd aliasFuel (.Discriminant pl) destTy = true) :
    ∃ ref rs ts cs trs td v0 vs',
      pl.ty = .Adt ref ∧
      LLBC.isNonNullRef krate.erase ref.erase = false ∧
      LLBC.isDynMetadataRef krate.erase ref.erase = false ∧
      ((ref.builtin == some BuiltinTy.Box) ||
        (((krate.typeDecls[ref.id]?).join).map (fun td => LLBC.isBoxTypeDecl td.erase) |>.getD false)) = false ∧
      (ref.builtin == some BuiltinTy.Str) = false ∧
      (SymTy.ofLLBCTy? krate aliasFuel pl.ty).map (·.substRegion RegionVar.normalizeSig) =
        some (.adt ref.id rs ts cs trs) ∧
      (krate.typeDecls[ref.id]?).join = some td ∧
      td.kind = .Enum (v0 :: vs') := by
  unfold checkRvalAstWf at h
  have hm := ((Bool.and_eq_true _ _).mp h).2
  cases hpl : pl.ty with
  | Adt ref =>
    rw [hpl] at hm
    dsimp only at hm
    cases hnNN : LLBC.isNonNullRef krate.erase ref.erase with
    | true => simp [hnNN] at hm
    | false =>
      cases hnDyn : LLBC.isDynMetadataRef krate.erase ref.erase with
      | true => simp [hnNN, hnDyn] at hm
      | false =>
        cases hnBox : (Bool.or (ref.builtin == some BuiltinTy.Box)
            (((krate.typeDecls[ref.id]?).join).map (fun td => LLBC.isBoxTypeDecl td.erase) |>.getD false)) with
        | true => simp [hnNN, hnDyn, hnBox] at hm
        | false =>
          cases hnStr : (ref.builtin == some BuiltinTy.Str) with
          | true => simp [hnNN, hnDyn, hnBox, hnStr] at hm
          | false =>
            simp only [hnNN, hnDyn, hnBox, hnStr, Bool.not_false, Bool.true_and] at hm
            cases hof : (SymTy.ofLLBCTy? krate aliasFuel (.Adt ref)).map
                (·.substRegion RegionVar.normalizeSig) with
            | none => rw [hof] at hm; cases hm
            | some τ =>
              rw [hof] at hm
              cases τ with
              | adt tid rs ts cs trs =>
                dsimp only at hm
                have ⟨hid_b, hrest⟩ := (Bool.and_eq_true _ _).mp hm
                have hid : ref.id = tid := beq_iff_eq.mp hid_b
                subst hid
                cases htd : (krate.typeDecls[ref.id]?).join with
                | none => rw [htd] at hrest; cases hrest
                | some td =>
                  rw [htd] at hrest; dsimp only at hrest
                  cases htk : td.kind with
                  | Enum vs =>
                    rw [htk] at hrest
                    cases vs with
                    | nil => cases hrest
                    | cons v0 vs' =>
                      exact ⟨ref, rs, ts, cs, trs, td, v0, vs', rfl, hnNN, hnDyn, hnBox, hnStr, rfl, rfl, htk⟩
                  | _ => rw [htk] at hrest; cases hrest
              | _ => cases hm
  | _ => rw [hpl] at hm; cases hm

/-- Concrete discharger for `BodySoundLinkInputs.hswitch_enum_m` (`CharonSwitchEnumMHyp`). -/
theorem mkCharonSwitchEnumMHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl} {aliasFuel : Nat}
    {ac : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ac}
    (hkrate : ac.krate = krate.erase) (hptr8 : ac.ptrSize = 8)
    (halign : checkCrateBundleEnumsAlign krate pc.bundle = true)
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hstmtToAst : ∀ s, stmtWf s → stmtBodyAstWf krate pc.bundle fd aliasFuel s) :
    CharonSwitchEnumMHyp ac ci stmtWf := by
  intro data branches _ p ptId mPt _ hsw hscrut henum hlow hres
  have henum_k : LLBC.isEnumPlaceTy krate.erase p.ty.erase = true := hkrate ▸ henum
  have ⟨_, _, hrv, _⟩ := checkStmtBodyAstWf_switch_enum (hstmtToAst _ hsw) hscrut henum_k
  obtain ⟨ref, _, _, _, _, td, v0, vs', hp_ty, hnNN, hnDyn, hnBox, hnStr, _, htd, htk⟩ :=
    checkRvalAstWf_discriminant_inv hrv
  have hlow_k : LLBC.TyLowers krate.erase 8 pc.bundle (.Adt ref.erase) ptId := by
    simpa [hkrate, hptr8, hp_ty, Ty.erase, eraseTy] using hlow
  have hnBox_e :
      ((ref.erase.builtin == some BuiltinTy.Box) ||
        ((LLBC.getTypeDecl? krate.erase ref.erase.id).map LLBC.isBoxTypeDecl |>.getD false)) = false := by
    rcases ref with ⟨id, g, b⟩
    simpa [TypeDeclRef.erase, bsii_getTypeDecl?_erase_eq, Option.map_map] using hnBox
  have hnStr_e : (ref.erase.builtin == some BuiltinTy.Str) = false := by
    rcases ref with ⟨id, g, b⟩; exact hnStr
  obtain ⟨tArgs, cArgs, trArgs, hgetP⟩ := tyLowers_adt_getPolyTy? hnBox_e hnNN hnDyn hnStr_e hlow_k
  have hgetP' : getPolyTy? pc.bundle ptId = .ok (.Adt ref.id tArgs cArgs trArgs) := by
    rcases ref with ⟨id, g, b⟩; exact hgetP
  obtain ⟨r, hr, hr_ty⟩ := instCtx_resolvePoly?_of_resolvePolyTy? ac.κ hres
  obtain ⟨adt, hadt⟩ := findAdt?_ok_of_resolvePoly? (fuel := 63) hgetP' hr
  obtain ⟨_, _, hfwd_adt⟩ := checkCrateBundleEnumsAlign_forward halign htd htk
  obtain ⟨b_vs, hnotBox, hbk, _⟩ := hfwd_adt adt hadt
  obtain ⟨_, _, _, _, vmap, discTy, disc_e, sz, al, _, _, hrty_eq, _⟩ :=
    ac.κ.resolvePoly?_enum_inv (fuel := 63) hgetP' hadt hnotBox hbk hr
  exact ⟨vmap, discTy, disc_e, sz, al, hr_ty.symm.trans hrty_eq⟩

/-- Unconditional `CharonSwitchEnumTyHyp` whenever every `.Copy pl` switch scrutinee in the function
    body is an enum (`checkAllCopySwitchesAreEnumsFun krate fd = true`, which also holds whenever
    bool/integer switches use `.Move` or `.Const` scrutinees). -/
theorem mkCharonSwitchEnumTyHyp_of_allCopyEnums
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hkrate : ac.krate = krate.erase)
    (hallEnums : ∀ d brs, stmtWf (.Switch d brs) →
      checkAllCopySwitchesAreEnumsStmt krate (.Switch d brs) = true) :
    CharonSwitchEnumTyHyp sc ac ci TermPost extPin stmtWf := by
  intro data branches _ pl _ hsw hscrut _ _ _ _
  have h1 := checkStmtTree_onNode (hallEnums data branches hsw)
  dsimp only [checkCopySwitchIsEnumNode] at h1
  rw [hscrut] at h1
  iintro _
  ipureintro
  rwa [hkrate]

/-- `AstState` + `CharonSimInvCtrl`-guarded `SymEval` enum-switch place-typing obligation
    (`[P1-B118-2]`): retains both `Nonempty (AstState T ac ci ((Statement.Switch data branches).erase :: rest))`
    and `CharonSimInvCtrl sc ci TermPost fr Ω₀ env_exec extPin` alongside `stmtWf`, preventing
    synthetic out-of-function places or unbacked `Ω₀` states from refuting `isEnumPlaceTy`. -/
def CharonSwitchEnumPlaceTyped
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (stmtWf : MiniRust.LLBC.Reg.Statement → Prop := fun _ => True) : Prop :=
  ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Reg.Block)
    (rest : List _root_.MiniRust.LLBC.Statement) (pl : MiniRust.LLBC.Reg.Place),
    Nonempty (AstState T ac ci ((Statement.Switch data branches).erase :: rest)) →
    stmtWf (.Switch data branches) →
    data.scrutinee = .Copy pl →
    ∀ (fr : StackFrame (BasicMem T)) (Ω₀ : SymState) (env_exec : SymExecEnv sc.ctx),
      ((∃ Ω₁ sp t tyId vid disc fs adtTy it_pl,
          EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₀ pl sp Ω₁ it_pl ∧
          PlaceBoundsOk Ω₁ sp ∧ ResolvePlaceRead Ω₁ sp t ∧
          ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t (.variant tyId vid disc fs) adtTy) ∨
       (∃ Ω₁ sp h_scrut tyId σ rs ts cs trs enumBranches it_pl,
          EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₀ pl sp Ω₁ it_pl ∧
          PlaceBoundsOk Ω₁ sp ∧ ResolvePlace Ω₁ sp h_scrut ∧
          (h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨
           h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs))) ∧
          ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches)) →
      CharonSimInvCtrl sc ci TermPost fr Ω₀ env_exec extPin ⊢@{IProp GF}
        ⌜LLBC.isEnumPlaceTy krate.erase pl.ty.erase = true⌝

/-- General `CharonSwitchEnumTyHyp` constructor preserving both `Nonempty (AstState ...)` and
    `CharonSimInvCtrl` (`[P1-B118-2]`). -/
theorem mkCharonSwitchEnumTyHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hkrate : ac.krate = krate.erase)
    (htyped : CharonSwitchEnumPlaceTyped sc ac ci TermPost extPin stmtWf) :
    CharonSwitchEnumTyHyp sc ac ci TermPost extPin stmtWf := by
  intro data branches rest pl hst hsw hscrut fr Ω₀ env_exec hdisj
  rw [hkrate]
  exact htyped data branches rest pl hst hsw hscrut fr Ω₀ env_exec hdisj

/-- Zero-hook Iris proof of `BodySoundLinkInputs.enumConcreteFocus` (`EnumSwitchConcreteFocusHyp`)
    via pending-free `hrwf.enumSwitchConcrete_focus_p2` (`Batch 157 [P1-1]` — zero `.I128` `PolyTyId`,
    zero `placeSymTy_compat`, zero `dropPlainScalarPending_p2`). -/
theorem mkEnumSwitchConcreteFocusHyp {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hrwf : CharonRvalStaticWf sc ac)
    (ci : AstCallerInfo T ac) (TermPost : TerminationInfo → IProp GF)
    {extHook : CharonExtPinHook T GF sc}
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (_hstab : CharonExtPinExprStable sc extHook)
    (_halign : checkCrateBundleEnumsAlign krate pc.bundle = true)
    (hstmtToAst : ∀ s, stmtWf s → stmtBodyAstWf krate pc.bundle fd sc.ctx.aliasFuel s) :
    EnumSwitchConcreteFocusHyp hrwf ci TermPost extHook stmtWf := by
  intro fr Ω₁ env₁ pl sp p_sub subTy t tyId vid disc fs adtTy hsw henum hbounds hres hread
  rcases hsw with ⟨d_sw, brs_sw, hsw_wf, hscrut_eq⟩
  have henum_k : LLBC.isEnumPlaceTy krate.erase pl.ty.erase = true := hwf.hkrate ▸ henum
  obtain ⟨hpl_ast, _, _, ptId, hlow_k⟩ :=
    checkStmtBodyAstWf_switch_enum (hstmtToAst _ hsw_wf) hscrut_eq henum_k
  have hlow : LLBC.TyLowers ac.krate ac.ptrSize pc.bundle pl.ty.erase ptId := by
    simpa [hwf.hkrate, hwf.hptr8] using hlow_k
  iintro HsimF
  ihave Hfoc := hrwf.enumSwitchConcrete_focus_p2 fr Ω₁ env₁ pl sp p_sub subTy t tyId vid disc fs adtTy
    hpl_ast hbounds hres hread hlow $$ HsimF
  iapply (LUpd_mono ac.κ ci.γt ci.γf) $$ [] Hfoc
  iintro ⟨%variants, %dt, %d_m, %sz, %al, %dq, %d, %data, %⟨hsub, hwf_e, hsz_b, hp_b1, hp_b2, hd_eq⟩, Hpts, Hinb, Hclose⟩
  subst hd_eq
  subst hsub
  iexists variants, dt, d_m, sz, al, dq, data
  isplitr
  · ipureintro; exact ⟨rfl, hwf_e, hsz_b, hp_b1, hp_b2⟩
  isplitl [Hpts]; · iexact Hpts
  isplitl [Hinb]; · iexact Hinb
  iexact Hclose

/-- Non-destructive `CharonStateInterpBody` symbolic-enum switch invariant (`[P1-B118-1]`, `[P2-1]`,
    `CharonSimInvFocused`): threads `(pl, sp, hsw, henum, hpl_ast, hmatch, hbounds, hres)` and
    preserves `wit : CharonStateWit sc γt Ω₁ env₁` on `CharonStateInterpBody` so `placeStepPin wit.placeValWit`
    remains coupled inside `CharonSimInvFocused`. -/
def CharonEnumSwitchSymInv {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (stmtWf : MiniRust.LLBC.Reg.Statement → Prop := fun _ => True) : Prop :=
  ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω₁ : SymState) (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
    (h_scrut : SymHole) (tyId : TypeDeclId) (σ : SymId)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (enumBranches : List ExpandEnumBranch) (env₁ : SymExecEnv sc.ctx)
    (a_enum : sc.ctx.carrier (.adt tyId rs ts cs trs))
    (vid : VariantId) (disc : Int) (fieldTys : List SymTy)
    (tup : rightProdType (fieldTys.map sc.ctx.carrier)) (br : ExpandEnumBranch),
    (∃ d brs, stmtWf (.Switch d brs) ∧ d.scrutinee = .Copy pl) →
    LLBC.isEnumPlaceTy krate.erase pl.ty.erase = true →
    checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
    symPlaceMatchesPlace pl sp = true →
    PlaceBoundsOk Ω₁ sp →
    ResolvePlace Ω₁ sp h_scrut →
    (∀ td k_vs, (krate.typeDecls[tyId]?).join = some td → td.kind = .Enum k_vs →
      (k_vs.map (·.discriminant.value)).Nodup) →
    (h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨
      h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs))) →
    ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches →
    env₁.vals σ (.adt tyId rs ts cs trs) = some a_enum →
    sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = some (vid, disc, ⟨fieldTys, tup⟩) →
    enumBranches.find? (fun b => b.disc == disc) = some br →
    ∀ (wit : CharonStateWit sc γt Ω₁ env₁),
      CharonStateInterpBody sc γt γf fr Ω₁ env₁ wit extHook ⊢@{IProp GF}
        ⌜(h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)) →
            ExpandSymBAligned Ω₁ (.symHole h_scrut) enumBranches) ∧
          ExpandSymEnumBridge sc γt γf fr Ω₁ h_scrut tyId σ rs ts cs trs
            enumBranches env₁ br fieldTys tup extHook⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω₁ env₁ wit extHook

/-- Complete Iris proof of `BodySoundLinkInputs.enumSymFocus` (`EnumSwitchSymFocusHyp`) via
    pending-free `hrwf.enumSwitchSym_focus_p2` + `wit`-preserving `CharonEnumSwitchSymInv`
    (`Batch 157 [P1-1]` — zero `.I128` `PolyTyId`, zero `placeSymTy_compat`, zero `dropPlainScalarPending_p2`). -/
theorem mkEnumSwitchSymFocusHyp {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ac)
    (hrwf : CharonRvalStaticWf sc ac)
    (ci : AstCallerInfo T ac) (TermPost : TerminationInfo → IProp GF)
    {extHook : CharonExtPinHook T GF sc}
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (_hstab : CharonExtPinExprStable sc extHook)
    (halign : checkCrateBundleEnumsAlign krate pc.bundle = true)
    (hstmtToAst : ∀ s, stmtWf s → stmtBodyAstWf krate pc.bundle fd sc.ctx.aliasFuel s)
    (hsymInv : CharonEnumSwitchSymInv sc extHook stmtWf) :
    EnumSwitchSymFocusHyp hrwf ci TermPost extHook stmtWf := by
  intro fr Ω₁ env₁ pl sp p_sub subTy h_scrut tyId σ rs ts cs trs enumBranches
    a_enum vid disc fieldTys tup br hsw henum hbounds hres hread hex ha hunp hfind
  rcases hsw with ⟨d_sw, brs_sw, hsw_wf, hscrut_eq⟩
  have hsw_ex : ∃ d brs, stmtWf (.Switch d brs) ∧ d.scrutinee = .Copy pl :=
    ⟨d_sw, brs_sw, hsw_wf, hscrut_eq⟩
  have henum_k : LLBC.isEnumPlaceTy krate.erase pl.ty.erase = true := hwf.hkrate ▸ henum
  obtain ⟨hpl_ast, _, _, ptId, hlow_k⟩ :=
    checkStmtBodyAstWf_switch_enum (hstmtToAst _ hsw_wf) hscrut_eq henum_k
  have hlow : LLBC.TyLowers ac.krate ac.ptrSize pc.bundle pl.ty.erase ptId := by
    simpa [hwf.hkrate, hwf.hptr8] using hlow_k
  have hnd_tyId : ∀ td' k_vs', (krate.typeDecls[tyId]?).join = some td' → td'.kind = .Enum k_vs' →
      (k_vs'.map (·.discriminant.value)).Nodup :=
    fun _ _ htd' htk' => (checkCrateBundleEnumsAlign_forward halign htd' htk').1
  obtain ⟨_, _, _, _, _, _, _, hbr_mem, hbr_disc, hbr_uniq⟩ :=
    expandSymEnum_find_branch_inv hex hfind hnd_tyId
  obtain ⟨v_sym, hv_read, hv_kind⟩ :
      ∃ v_sym : SymVal,
        (SymReadTarget.symHole h_scrut).read? Ω₁ = some v_sym ∧
        (v_sym = .sym σ (.adt tyId rs ts cs trs) ∨ v_sym = .symB σ (.adt tyId rs ts cs trs)) := by
    rcases hread with hr | hr
    · exact ⟨.sym σ (.adt tyId rs ts cs trs), hr, Or.inl rfl⟩
    · exact ⟨.symB σ (.adt tyId rs ts cs trs), hr, Or.inr rfl⟩
  have hread_tgt : ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁
      (.symHole h_scrut) v_sym (.adt tyId rs ts cs trs) :=
    readTargetVal_of_symEnumHole hv_read hv_kind
  iintro HsimF
  unfold CharonSimInvFocused
  icases HsimF with ⟨%⟨hmatch, hNoUb₀⟩, ⟨%wit₁, Hpin, Hbody₁⟩, Hpool₀, Hext₀⟩
  icases (hsymInv ci.γt ci.γf fr Ω₁ pl sp h_scrut tyId σ rs ts cs trs enumBranches env₁
    a_enum vid disc fieldTys tup br hsw_ex henum_k hpl_ast hmatch hbounds hres
    hnd_tyId hread hex ha hunp hfind wit₁) $$ Hbody₁ with
    ⟨%⟨hsymB_align, hbridge⟩, Hbody₁⟩
  ihave HsimF' : CharonSimInvFocused hrwf.base.placeStepPin sc ci TermPost .empty fr Ω₁ env₁ extHook pl sp p_sub subTy
    $$ [Hpin Hbody₁ Hpool₀ Hext₀]
  · unfold CharonSimInvFocused
    isplitr; · ipureintro; exact ⟨hmatch, hNoUb₀⟩
    isplitl [Hpin Hbody₁]; · iexists wit₁; iframe Hpin Hbody₁
    iframe Hpool₀ Hext₀
  ihave Hfoc := hrwf.enumSwitchSym_focus_p2
    (payload := ⟨fieldTys, tup⟩)
    fr Ω₁ env₁ pl sp p_sub subTy (.symHole h_scrut) v_sym σ tyId rs ts cs trs
    a_enum vid disc hpl_ast hbounds hres.to_read hread_tgt hv_kind ha hunp hlow
    $$ HsimF'
  iapply (LUpd_mono ac.κ ci.γt ci.γf) $$ [] Hfoc
  iintro ⟨%variants, %dt, %d_m, %sz, %al, %dq, %d, %data, %⟨hsub, hwf_e, hsz_b, hp_b1, hp_b2, hd_eq⟩, Hpts, Hinb, Hclose⟩
  subst hd_eq
  subst hsub
  iexists variants, dt, d_m, sz, al, dq, data
  isplitr
  · ipureintro
    exact ⟨rfl, hwf_e, hsz_b, hp_b1, hp_b2, hbr_mem, hbr_disc, hbr_uniq, hsymB_align, hbridge⟩
  isplitl [Hpts]; · iexact Hpts
  isplitl [Hinb]; · iexact Hinb
  iexact Hclose

/-- Zero-hook `EnumSwitchSymFocusHyp` whenever `stmtWf` certifies there are no enum `.Copy`
    switches in the function body (`checkNoEnumCopySwitchesFun krate fd = true`). -/
theorem mkEnumSwitchSymFocusHyp_noEnumSwitches {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hkrate : ac.krate = krate.erase)
    (hrwf : CharonRvalStaticWf sc ac)
    (ci : AstCallerInfo T ac) (TermPost : TerminationInfo → IProp GF)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (hnoEnum : ∀ d brs, stmtWf (.Switch d brs) →
      checkNoEnumCopySwitchesStmt krate (.Switch d brs) = true) :
    EnumSwitchSymFocusHyp hrwf ci TermPost extHook stmtWf := by
  intro _ _ _ pl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsw henum _ _ _ _ _ _ _
  rcases hsw with ⟨d_sw, brs_sw, hsw_wf, hscrut_eq⟩
  have h1 := checkStmtTree_onNode (hnoEnum d_sw brs_sw hsw_wf)
  dsimp only [checkNoEnumCopySwitchNode] at h1
  have henum_k : LLBC.isEnumPlaceTy krate.erase pl.ty.erase = true := hkrate ▸ henum
  rw [hscrut_eq] at h1
  dsimp only at h1
  rw [henum_k] at h1
  cases h1

end EnumSwitchAndFocus

/-! ## Section 5: Master `BodySoundLinkInputs` & `SymEvalStmtsSoundHyp` Assemblers -/

section MasterAssemblers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Reducible alias for `BodySoundLinkInputs.hnbox_oracle`. -/
abbrev NotShallowBoxDropOracleHyp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel) : Prop :=
  ∀ (fnOp : FnOperand) (entry : CallSpecEntry Eff krate hvalid.stdCtx),
    callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
      (layouts := hvalid.layouts) (dicts := hvalid.dicts)
      (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
      (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
      fnOp = some entry →
    isShallowBoxDropCall krate fnOp = false

/-- Reducible alias for `BodySoundLinkInputs.exec_call_core`. -/
abbrev ExecCallCoreHyp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Prop :=
  ∀ (fr : StackFrame (BasicMem T))
    {Ω Ω_destPre Ω_preArgs Ω_args Ω_mid Ω_dest : SymState}
    {c : MiniRust.LLBC.Reg.Call} {dest : MiniRust.LLBC.Reg.Place} {uw : MiniRust.LLBC.Reg.Block}
    {entry : CallSpecEntry Eff krate sc.ctx}
    {sp_dest : SymPlace}
    {it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h_destPre h_destPost : SymHole} {v_old : SymVal} {τ_dest : SymTy}
    {argVals : List SymVal} {v_ret : SymVal}
    {it_args : SymExecEnv sc.ctx →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × rightProdType (entry.inputTys.map sc.ctx.carrier))}
    (matchAbs : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
    {rest : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ac ci (.Call c.erase dest.erase uw.erase :: rest))
    (hsc : sc.ctx = hvalid.ctx),
    st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
              state := .Enabled, unwind_payloads := ci.up } →
    (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
      (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
      sc.ctx (hsc.trans hcallees.hstd).symm) c.func = some entry →
    isShallowBoxDropCall krate c.func = false →
    EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω dest sp_dest Ω_destPre it_dest →
    PlaceBoundsOk Ω_destPre sp_dest → ResolvePlace Ω_destPre sp_dest h_destPre →
    noAliasedBoxDerefPtr Ω_destPre sp_dest = true → h_destPre.insideLoanShr = false →
    h_destPre.read? Ω_destPre = some v_old → v_old.hasNoLoansOrBorrows = true →
    placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest →
    h_destPre.write? Ω_destPre (.bot τ_dest) = some Ω_preArgs →
    EvalOperands krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_preArgs c.args argVals entry.inputTys Ω_args it_args →
    ResolvePlace Ω_mid sp_dest h_destPost → h_destPost.insideLoanShr = false →
    entry.outputTy.eqUpToRegions τ_dest = true →
    h_destPost.write? Ω_mid v_ret = some Ω_dest →
    fdCallAstWf krate fd sc.ctx.aliasFuel c dest = true →
    ∀ (Ψ_call : SymExecEnv sc.ctx → IProp GF),
      let hc := hsc.trans hcallees.hstd
      let e_std := callSpecEntryToStd hc entry
      let f_std := fun a_args =>
        cast (by simp only [CallSpecResult, e_std.hsigOut])
          (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
      (□ ▷ ∀ (fnName : FnName) (mfn : Function)
          (binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info),
        ⌜hcallees.callResolvesTo c.func fnName ∧
          pc.env.prog.functions.get fnName = some mfn⌝ -∗
        lfn_spec pc TermPost mfn
          (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
            sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec)) -∗
      ▷ LUpd1 ac.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonSimInvCall sc ci TermPost fr Ω env_exec extHook ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do
              let env₀ ← it_dest env_exec
              let (env₁, argTup) ← it_args env₀
              let callRes ← entry.callModel argTup
              pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call ∗
          (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ac ci rest),
            ⌜Thread.SameRuntime st.th st'.th ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                         state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            Ψ_call env_call -∗
            CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extHook -∗
            LAstWP ac ci TermPost ci.entryMask rest post st')) -∗
      LAstWP ac ci TermPost ci.entryMask (.Call c.erase dest.erase uw.erase :: rest) post st

/-- General concrete constructor for `BodySoundLinkInputs` over `stmtBodyAstWf`, assembling
    `hclosed`, `hbodyWf`, `hstmtToDropAst`, `hstmtToCallAst`, `hstmtToRval`, `hstmtToSwitchOp`,
    `hrefId`, `hrelStaticOk`, `enumConcreteFocus`, `enumSymFocus`, `hswitch_enum_ty`, and
    `hswitch_enum_m`. -/
noncomputable def mkBodySoundLinkInputs
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hwf : CharonFunStaticWf sc ac)
    (hrwf : CharonRvalStaticWf sc ac)
    (hsc_env : sc.env = hvalid.env)
    (hsc_bridge : HEq sc.bridge hvalid.bridge)
    (hinst : fnEnv.instValid hvalid)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (hstab : CharonExtPinExprStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook)
    (halign : checkCrateBundleEnumsAlign krate pc.bundle = true)
    (hfunAst : checkFunBodyAstWf krate pc.bundle sc.ctx.aliasFuel fd = true)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hdropLoanExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (reorgLeaves : ReorgFreezeLeafHandlers sc extHook)
    (relLeaves : StateRelLeafHandlers sc extHook)
    (dropOps : DropPlaceOps sc ac ci TermPost .empty extHook := mkDropPlaceOps hwf ci TermPost .empty hstab)
    (dropAlign : DropLoweringAlignHyp sc ac tbl TermPost hvalid fnEnv callees hcallees)
    (hnbox_oracle : NotShallowBoxDropOracleHyp hvalid callees)
    (exec_call_core : ExecCallCoreHyp sc ac ci TermPost tbl fnEnv hvalid callees hcallees extHook)
    (hsymInv : CharonEnumSwitchSymInv sc extHook
      (stmtBodyAstWfInFun krate pc.bundle sc.ctx.aliasFuel fd))
    (hswitchTyped : CharonSwitchEnumPlaceTyped sc ac ci TermPost extHook
      (stmtBodyAstWfInFun krate pc.bundle sc.ctx.aliasFuel fd)) :
    BodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
      (stmtBodyAstWfInFun krate pc.bundle sc.ctx.aliasFuel fd) where
  hwf := hwf
  hrwf := hrwf
  hsc_env := hsc_env
  hsc_bridge := hsc_bridge
  hinst := hinst
  hNoUb := hNoUb
  hstab := hstab
  hunsizeStab := hunsizeStab
  hclosed := mkStmtWfInFunClosed krate pc.bundle sc.ctx.aliasFuel fd
  hbodyWf s hs := ⟨mkBodyStmtWf_of_check hfunAst s hs, by
    unfold stmtInFunBody
    cases hsb : fd.body with
    | none => simp [hsb] at hs
    | some sb => simp only [hsb, Option.map_some, Option.getD_some] at hs; exact .root hs⟩
  hstmtToDropAst pl fnPtr kind uw h := (mkStmtToDropPlaceWf pl fnPtr kind uw h.1).2
  hstmtToCallAst c dest uw h := mkStmtToCallFdAstWf c dest uw h.1
  hstmtToRval _ _ hnb h := mkStmtToRvalWf _ _ hnb h.1
  hstmtToSwitchOp _ _ h := mkStmtToSwitchOpWf _ _ h.1
  hstmtToAssertOp a uw h := (mkStmtToAssertOpWf a uw h.1).2
  hdropArg := hdropArg
  hrefId := mkHrefId_of_bundleEnumsAlign halign
  reorgLeaves := reorgLeaves
  relLeaves := relLeaves
  hrelStaticOk := mkStateRelStaticSideOk hwf hDeinit hdropLoanExt
  dropOps := dropOps
  dropAlign := dropAlign
  hnbox_oracle := hnbox_oracle
  exec_call_core := exec_call_core
  enumConcreteFocus := mkEnumSwitchConcreteFocusHyp hwf hrwf ci TermPost hstab halign (fun _ h => h.1)
  enumSymFocus := mkEnumSwitchSymFocusHyp hwf hrwf ci TermPost hstab halign (fun _ h => h.1) hsymInv
  hswitch_enum_ty := mkCharonSwitchEnumTyHyp sc ac ci TermPost extHook hwf.hkrate hswitchTyped
  hswitch_enum_m := mkCharonSwitchEnumMHyp (fd := fd) hwf.hkrate hwf.hptr8 halign (fun _ h => h.1)

/-- Specialized `BodySoundLinkInputs` constructor for functions where `checkAllCopySwitchesAreEnumsFun`
    holds `by decide` (discharging `hswitch_enum_ty` unconditionally without `CharonSwitchEnumPlaceTyped`). -/
noncomputable def mkBodySoundLinkInputs_allCopyEnums
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hwf : CharonFunStaticWf sc ac)
    (hrwf : CharonRvalStaticWf sc ac)
    (hsc_env : sc.env = hvalid.env)
    (hsc_bridge : HEq sc.bridge hvalid.bridge)
    (hinst : fnEnv.instValid hvalid)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (hstab : CharonExtPinExprStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook)
    (halign : checkCrateBundleEnumsAlign krate pc.bundle = true)
    (hfunAst : checkFunBodyAstWf krate pc.bundle sc.ctx.aliasFuel fd = true)
    (hallCopyEnums : checkAllCopySwitchesAreEnumsFun krate fd = true)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hdropLoanExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (reorgLeaves : ReorgFreezeLeafHandlers sc extHook)
    (relLeaves : StateRelLeafHandlers sc extHook)
    (dropOps : DropPlaceOps sc ac ci TermPost .empty extHook := mkDropPlaceOps hwf ci TermPost .empty hstab)
    (dropAlign : DropLoweringAlignHyp sc ac tbl TermPost hvalid fnEnv callees hcallees)
    (hnbox_oracle : NotShallowBoxDropOracleHyp hvalid callees)
    (exec_call_core : ExecCallCoreHyp sc ac ci TermPost tbl fnEnv hvalid callees hcallees extHook)
    (hsymInv : CharonEnumSwitchSymInv sc extHook
      (stmtBodyAstWfAllCopyEnums krate pc.bundle fd sc.ctx.aliasFuel)) :
    BodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
      (stmtBodyAstWfAllCopyEnums krate pc.bundle fd sc.ctx.aliasFuel) where
  hwf := hwf
  hrwf := hrwf
  hsc_env := hsc_env
  hsc_bridge := hsc_bridge
  hinst := hinst
  hNoUb := hNoUb
  hstab := hstab
  hunsizeStab := hunsizeStab
  hclosed := mkStmtWfAllCopyEnumsClosed krate pc.bundle fd sc.ctx.aliasFuel
  hbodyWf s hs := ⟨mkBodyStmtWf_of_check hfunAst s hs, by
    unfold checkAllCopySwitchesAreEnumsFun at hallCopyEnums
    cases hsb : fd.body with
    | none => simp [hsb] at hs
    | some sb =>
      rw [hsb] at hallCopyEnums
      simp only [hsb, Option.map_some, Option.getD_some] at hs
      exact checkAllCopySwitchesAreEnumsStmts_mem hallCopyEnums s hs⟩
  hstmtToDropAst pl fnPtr kind uw h := (mkStmtToDropPlaceWf pl fnPtr kind uw h.1).2
  hstmtToCallAst c dest uw h := mkStmtToCallFdAstWf c dest uw h.1
  hstmtToRval _ _ hnb h := mkStmtToRvalWf _ _ hnb h.1
  hstmtToSwitchOp _ _ h := mkStmtToSwitchOpWf _ _ h.1
  hstmtToAssertOp a uw h := (mkStmtToAssertOpWf a uw h.1).2
  hdropArg := hdropArg
  hrefId := mkHrefId_of_bundleEnumsAlign halign
  reorgLeaves := reorgLeaves
  relLeaves := relLeaves
  hrelStaticOk := mkStateRelStaticSideOk hwf hDeinit hdropLoanExt
  dropOps := dropOps
  dropAlign := dropAlign
  hnbox_oracle := hnbox_oracle
  exec_call_core := exec_call_core
  enumConcreteFocus := mkEnumSwitchConcreteFocusHyp hwf hrwf ci TermPost hstab halign (fun _ h => h.1)
  enumSymFocus := mkEnumSwitchSymFocusHyp hwf hrwf ci TermPost hstab halign (fun _ h => h.1) hsymInv
  hswitch_enum_ty := mkCharonSwitchEnumTyHyp_of_allCopyEnums sc ac ci TermPost extHook hwf.hkrate (fun _ _ h => h.2)
  hswitch_enum_m := mkCharonSwitchEnumMHyp (fd := fd) hwf.hkrate hwf.hptr8 halign (fun _ h => h.1)

/-- Zero-switch-hook `BodySoundLinkInputs` constructor for functions without `.Copy` switches
    (`checkAllCopySwitchesAreEnumsFun = true` and `checkNoEnumCopySwitchesFun = true`, holding
    `by decide` on straight-line / loop / call functions whose bool or integer switches use `.Move`
    or `.Const` scrutinees). Discharges all switch & enum fields with zero runtime assumptions. -/
noncomputable def mkBodySoundLinkInputs_noEnumSwitches
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty) (ci : AstCallerInfo T ac)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hwf : CharonFunStaticWf sc ac)
    (hrwf : CharonRvalStaticWf sc ac)
    (hsc_env : sc.env = hvalid.env)
    (hsc_bridge : HEq sc.bridge hvalid.bridge)
    (hinst : fnEnv.instValid hvalid)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (hstab : CharonExtPinExprStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook)
    (halign : checkCrateBundleEnumsAlign krate pc.bundle = true)
    (hfunAst : checkFunBodyAstWf krate pc.bundle sc.ctx.aliasFuel fd = true)
    (hallCopyEnums : checkAllCopySwitchesAreEnumsFun krate fd = true)
    (hnoEnumCopy : checkNoEnumCopySwitchesFun krate fd = true)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hdropLoanExt : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ac.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ac.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (reorgLeaves : ReorgFreezeLeafHandlers sc extHook)
    (relLeaves : StateRelLeafHandlers sc extHook)
    (dropOps : DropPlaceOps sc ac ci TermPost .empty extHook := mkDropPlaceOps hwf ci TermPost .empty hstab)
    (dropAlign : DropLoweringAlignHyp sc ac tbl TermPost hvalid fnEnv callees hcallees)
    (hnbox_oracle : NotShallowBoxDropOracleHyp hvalid callees)
    (exec_call_core : ExecCallCoreHyp sc ac ci TermPost tbl fnEnv hvalid callees hcallees extHook) :
    BodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extHook
      (stmtBodyAstWfNoEnumSwitches krate pc.bundle fd sc.ctx.aliasFuel) where
  hwf := hwf
  hrwf := hrwf
  hsc_env := hsc_env
  hsc_bridge := hsc_bridge
  hinst := hinst
  hNoUb := hNoUb
  hstab := hstab
  hunsizeStab := hunsizeStab
  hclosed := mkStmtWfNoEnumSwitchesClosed krate pc.bundle fd sc.ctx.aliasFuel
  hbodyWf s hs := ⟨⟨mkBodyStmtWf_of_check hfunAst s hs, by
    unfold checkAllCopySwitchesAreEnumsFun at hallCopyEnums
    cases hsb : fd.body with
    | none => simp [hsb] at hs
    | some sb =>
      rw [hsb] at hallCopyEnums
      simp only [hsb, Option.map_some, Option.getD_some] at hs
      exact checkAllCopySwitchesAreEnumsStmts_mem hallCopyEnums s hs⟩, by
    unfold checkNoEnumCopySwitchesFun at hnoEnumCopy
    cases hsb : fd.body with
    | none => simp [hsb] at hs
    | some sb =>
      rw [hsb] at hnoEnumCopy
      simp only [hsb, Option.map_some, Option.getD_some] at hs
      exact checkNoEnumCopySwitchesStmts_mem hnoEnumCopy s hs⟩
  hstmtToDropAst pl fnPtr kind uw h := (mkStmtToDropPlaceWf pl fnPtr kind uw h.1.1).2
  hstmtToCallAst c dest uw h := mkStmtToCallFdAstWf c dest uw h.1.1
  hstmtToRval _ _ hnb h := mkStmtToRvalWf _ _ hnb h.1.1
  hstmtToSwitchOp _ _ h := mkStmtToSwitchOpWf _ _ h.1.1
  hstmtToAssertOp a uw h := (mkStmtToAssertOpWf a uw h.1.1).2
  hdropArg := hdropArg
  hrefId := mkHrefId_of_bundleEnumsAlign halign
  reorgLeaves := reorgLeaves
  relLeaves := relLeaves
  hrelStaticOk := mkStateRelStaticSideOk hwf hDeinit hdropLoanExt
  dropOps := dropOps
  dropAlign := dropAlign
  hnbox_oracle := hnbox_oracle
  exec_call_core := exec_call_core
  enumConcreteFocus := mkEnumSwitchConcreteFocusHyp hwf hrwf ci TermPost hstab halign (fun _ h => h.1.1)
  enumSymFocus := mkEnumSwitchSymFocusHyp_noEnumSwitches hwf.hkrate hrwf ci TermPost extHook (fun _ _ h => h.2)
  hswitch_enum_ty := mkCharonSwitchEnumTyHyp_of_allCopyEnums sc ac ci TermPost extHook hwf.hkrate (fun _ _ h => h.1.2)
  hswitch_enum_m := mkCharonSwitchEnumMHyp (fd := fd) hwf.hkrate hwf.hptr8 halign (fun _ h => h.1.1)

/-- End-to-end whole-body `SymEvalStmtsSoundHyp` wrapper directly forwarding concrete
    `BodySoundLinkInputs` constructors into `BodySoundLinker.mkSymEvalStmtsSound_concrete`. -/
theorem mkSymEvalStmtsSound_of_concreteInputs
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (inputsOf :
      ∀ (ci : AstCallerInfo T ac)
        (hsc_ctx : sc.ctx = hvalid.ctx)
        (hcallees_sc : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
        (_hac_krate : ac.krate = krate.erase)
        (_hac_fd : ac.fd = fd.erase)
        (_hκ : sc.env.hκ.toInstCtx = ac.κ)
        (_hmsp : sc.MSpecs = MSpecs)
        (_hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝),
        BodySoundLinkInputs sc ac ci TermPost tbl fnEnv hvalid callees hcallees_sc hsc_ctx extHook stmtWf) :
    SymEvalStmtsSoundHyp sc ac TermPost tbl MSpecs fnEnv hvalid callees extHook :=
  mkSymEvalStmtsSound_concrete sc ac TermPost tbl MSpecs fnEnv hvalid callees extHook inputsOf

end MasterAssemblers

/-! ## Section 6: Silent Kernel Sanity Canaries (`private example`) -/

section BodySoundInputsInstCanaries

private noncomputable example : @checkCrateBundleEnumsAlign = @checkCrateBundleEnumsAlign := rfl
private noncomputable example : @findLoweredPolyTyId?_lowers = @findLoweredPolyTyId?_lowers := rfl
private noncomputable example : @mkHrefId_of_bundleEnumsAlign = @mkHrefId_of_bundleEnumsAlign := rfl
private noncomputable example : @checkFunBodyAstWf = @checkFunBodyAstWf := rfl
private noncomputable example : @mkStmtWfClosed = @mkStmtWfClosed := rfl
private noncomputable example : @mkBodyStmtWf_of_check = @mkBodyStmtWf_of_check := rfl
private noncomputable example : @mkStmtToRvalWf = @mkStmtToRvalWf := rfl
private noncomputable example : @mkStmtToSwitchOpWf = @mkStmtToSwitchOpWf := rfl
private noncomputable example : @mkDropRootArgWf_none = @mkDropRootArgWf_none := rfl
private noncomputable example : @mkDropRootArgWf_of_entryInit = @mkDropRootArgWf_of_entryInit := rfl
private noncomputable example : @mkStateRelStaticSideOk = @mkStateRelStaticSideOk := rfl
private noncomputable example : @mkStateRelStaticSideOk_mono = @mkStateRelStaticSideOk_mono := rfl
private noncomputable example : @mkNotShallowBoxDropOfOracle_guarded = @mkNotShallowBoxDropOfOracle_guarded := rfl
private noncomputable example : @mkNotShallowBoxDropOfOracle_std = @mkNotShallowBoxDropOfOracle_std := rfl
private noncomputable example : @noopDestructFnPtr_dropCalleeNeedsDrop_false = @noopDestructFnPtr_dropCalleeNeedsDrop_false := rfl
private noncomputable example : @checkPfAllDropsBuiltinNoop = @checkPfAllDropsBuiltinNoop := rfl
private noncomputable example : @mkDropLoweringAlignHyp_of_pfBuiltinNoop = @mkDropLoweringAlignHyp_of_pfBuiltinNoop := rfl
private noncomputable example : @mkDropLoweringAlignHyp_allNoopBundle = @mkDropLoweringAlignHyp_allNoopBundle := rfl
private noncomputable example : @mkDropLoweringAlignHyp = @mkDropLoweringAlignHyp := rfl
private noncomputable example : @mkCharonSwitchEnumMHyp = @mkCharonSwitchEnumMHyp := rfl
private noncomputable example : @mkCharonSwitchEnumTyHyp_of_allCopyEnums = @mkCharonSwitchEnumTyHyp_of_allCopyEnums := rfl
private noncomputable example : @mkCharonSwitchEnumTyHyp = @mkCharonSwitchEnumTyHyp := rfl
private noncomputable example : @mkEnumSwitchConcreteFocusHyp = @mkEnumSwitchConcreteFocusHyp := rfl
private noncomputable example : @mkEnumSwitchSymFocusHyp = @mkEnumSwitchSymFocusHyp := rfl
private noncomputable example : @mkEnumSwitchSymFocusHyp_noEnumSwitches = @mkEnumSwitchSymFocusHyp_noEnumSwitches := rfl
private noncomputable example : @mkBodySoundLinkInputs = @mkBodySoundLinkInputs := rfl
private noncomputable example : @mkBodySoundLinkInputs_allCopyEnums = @mkBodySoundLinkInputs_allCopyEnums := rfl
private noncomputable example : @mkBodySoundLinkInputs_noEnumSwitches = @mkBodySoundLinkInputs_noEnumSwitches := rfl
private noncomputable example : @mkSymEvalStmtsSound_of_concreteInputs = @mkSymEvalStmtsSound_of_concreteInputs := rfl

end BodySoundInputsInstCanaries

end Aeneas.IrisWP
