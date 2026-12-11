/-
  Wave 5 Flagship Showcase #1 (Part 3 Companion Module):
  Verified `mainPolyFun` & Universal-Oracle Polymorphic Adequacy
  (`LLBC/Showcases/PolySwapAndEnumAdequacy.lean`).
-/
import Proofs.LLBC.Showcases.PolySwapAndEnum

local stepindex Nat

namespace LLBC.Showcases.PolySwapAndEnum

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt

/-! ## Section 5: Part 3 — Verified `main` & Universal-Oracle Polymorphic Adequacy -/

section Part3MainAndAdequacy

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

/-- Specification for `mainPolyFun`: takes no arguments (`[]`) and returns unit (`.Tuple []`). -/
noncomputable def mainSpec : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = []⌝)
  Post := fun _ rv => iprop(⌜rv = .Tuple []⌝)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Free a borrowed stack slot `.alloc id` holding `.loanMut ℓ` from `LLBCFrame`, returning
    `stackSlotTok` and the persistent `(ℓ ↦addr stackPlace id ba)`. -/
private theorem main_free_stack_loanMut
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} (id : AllocId) (pty : PolyTyId) (ℓ : Loan) :
    locOwn (GF := GF) γf (.alloc id) pty (.loanMut ℓ) ⊢@{IProp GF}
      LUpd1 κ γt γf E F
        iprop(∃ (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜κ.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? X86_64 = some (.Sized sz al)⌝ ∗
          stackSlotTok X86_64 id .Stack ba sz al ∗
          (ℓ ↦addr stackPlace id ba)) := by
  unfold LUpd1 LUpd LLBCFrame locOwn
  iintro Hfrag ⟨%Ω, Hauth, Hcells⟩ Hpool
  icases frameMap_lookup $$ Hauth Hfrag with %hget
  icases (ownFrameCells_delete κ γt hget).mp $$ Hcells with ⟨Hcell, Hrest⟩
  imod frameMap_delete (.alloc id) ⟨pty, .loanMut ℓ⟩ $$ Hauth Hfrag with Hauth'
  imodintro
  isplitl [Hauth' Hrest]
  · iexists (Iris.Std.delete Ω (.alloc id))
    iframe Hauth' Hrest
  · iframe Hpool
    unfold locCells
    icases Hcell with ⟨%ba, %sz, %al, %rty, ⟨%hres, %hlay⟩, Htok, Hval⟩
    iunfold ownValPlace at Hval
    ihave #Haddr := evalTyAppPreds_ownPlace_loanMut_to_addr κ (TyApp.ofPoly κ pty) γt
      (stackPlace id ba) ℓ $$ Hval
    iexists ba, sz, al, rty
    isplitr; · ipureintro; exact ⟨hres, hlay⟩
    iframe Htok Haddr

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Transport `loanMutAppTok` between caller (`κ_caller, targId`) and callee (`κ_callee, tv0Id`)
    across an `ownValPlace` bi-entailment, producing `ownValNoAddr κ_callee γt refTv0Id (.borrowMut ℓ v)`. -/
private theorem main_loanMutTok_to_callee
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (κ_caller κ_callee : InstCtx X86_64 GF pc sem)
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (targId : PolyTyId) (v : LLBCVal)
    (_hne : v ≠ .bot) (_hno : v.hasOuterLoan = false)
    (h_tr : ownValPlace κ_callee γt p tv0Id v ⊣⊢@{IProp GF} ownValPlace κ_caller γt p targId v)
    (hres_ref : ∃ r, κ_callee.resolvePoly? refMutTv0Id false 64 = .ok r) :
    (ℓ ↦addr p) -∗
    loanMutAppTok κ_caller γt ℓ (TyApp.ofPoly κ_caller targId) v -∗
      ownValNoAddr κ_callee γt refMutTv0Id (.borrowMut ℓ v) := by
  iintro #Haddr Htok
  ihave Hplace_caller := loanMutAppTok_at_place κ_caller γt $$ Haddr Htok
  have hplace_ent : (evalTyAppPreds κ_caller (TyApp.ofPoly κ_caller targId)).ownPlace γt p v ⊢@{IProp GF}
      (evalTyAppPreds κ_callee (TyApp.ofPoly κ_callee tv0Id)).ownPlace γt p v := h_tr.mpr
  ihave Hplace_callee := hplace_ent $$ Hplace_caller
  obtain ⟨r_ref, hres_ref'⟩ := hres_ref
  have hgp_ref : getPolyTy? pc.bundle refMutTv0Id = .ok (.Ref .Mutable tv0Id) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hres_ref_app : TyApp.resolve? X86_64 pc κ_callee (TyApp.ofPoly κ_callee refMutTv0Id) false 64 = .ok r_ref :=
    (TyApp.resolve?_ofPoly pc κ_callee refMutTv0Id false 64).trans hres_ref'
  have hna_eq : ownValNoAddr κ_callee γt refMutTv0Id (.borrowMut ℓ v) =
      iprop(∃ p' : MrPlace, (ℓ ↦addr p') ∗ ownValPlace κ_callee γt p' tv0Id v) := by
    unfold ownValNoAddr ownValPlace
    exact evalTyAppPreds_poly_ownNoAddr_refMut κ_callee hres_ref_app
      (resolveList?_ofPoly_base κ_callee) (resolveTraitArgs?_ofPoly_clause κ_callee)
      hgp_ref γt ℓ v
  rw [hna_eq]
  iexists p
  isplitr; · iexact Haddr
  unfold ownValPlace
  iexact Hplace_callee

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Unpack `(ℓ ↦mut[κ, γt, pty] v)` + `(ℓ ↦addr p)` directly into `live_place_pts` at `rty.ty`. -/
private theorem main_loanMutTok_unpack_live
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (ℓ : Loan) (pty : PolyTyId) (v : LLBCVal) {rty : ResolvedTy}
    (hres : κ.resolvePoly? pty false 64 = .ok rty)
    (hsized : rty.pointee.layout.isSized = true)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true) (huc : v.hasNoOuterUnsafeCell = true)
    (hadt_v : rty.pointee.freeze = true ∨ v.hasNoOuterAdt = true) :
    (ℓ ↦addr p) -∗
    (ℓ ↦mut[κ, γt, pty] v) -∗
      ∃ mv : MrValue, live_place_pts X86_64 pc.env p (.own 1) mv rty.ty := by
  iintro #Haddr Htok
  iunfold loanMutTok at Htok
  icases Htok with ⟨%p', #Haddr', Hplace⟩
  icases loanAddrTok_agree_wand (GF := GF) $$ Haddr Haddr' with %hp_eq
  subst hp_eq
  icases (ownValPlace_iff_ownVal hFuel hSemWf κ hres hsized γt p v hno hbot huc hadt_v).mp $$ Hplace with
    ⟨%mv, Hpts, _, _⟩
  iexists mv
  iexact Hpts

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Helper: `concretizesPoly` and `ownNoAddr` for unit (`unitId`, `.fnDef`, `.Tuple []`) at `κ0`. -/
private theorem main_val_unit_facts
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (κ0 : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId)
    (harg_nil : κ0.tyArgs = []) (_hc_nil : κ0.constArgs = []) (htr_nil : κ0.traitArgs = []) :
    let r_unit := (swap_resolvePoly?_unitId hpoly κ0).choose
    (⊢@{IProp GF} val_valid X86_64 pc.env (.Tuple []) r_unit.ty) ∧
    (⊢@{IProp GF} concretizesPoly κ0 unitId .fnDef (.Tuple [])) ∧
    (⊢@{IProp GF} (evalTyAppPreds κ0 (TyApp.ofPoly κ0 unitId)).ownNoAddr γt .fnDef) := by
  intro r_unit
  obtain ⟨hres_unit, hunit_ty, _⟩ := (swap_resolvePoly?_unitId hpoly κ0).choose_spec
  have hgp_unit : getPolyTy? pc.bundle unitId = .ok .FnDef := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hres_app : TyApp.resolve? X86_64 pc κ0 (TyApp.ofPoly κ0 unitId) false 64 = .ok r_unit :=
    (TyApp.resolve?_ofPoly pc κ0 unitId false 64).trans hres_unit
  have hrl : TyApp.resolveList? X86_64 pc κ0 ((List.range κ0.tyArgs.length).map .base) true 64 = .ok [] := by
    simp [harg_nil, TyApp.resolveList?]; rfl
  have htrs : TyApp.resolveTraitArgs? X86_64 pc κ0 ((List.range κ0.traitArgs.length).map .clause) = .ok [] := by
    simp [htr_nil, TyApp.resolveTraitArgs?]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hunit_ty]
    exact swap_val_valid_unit pc.env
  · unfold concretizesPoly concretizesApp concretizesPolyApp
    simp only [TyApp.polyWith_true]
    dsimp only [TyApp.ofPoly] at hres_app ⊢
    rw [hres_app, hrl, htrs, hgp_unit]
    ipureintro; exact ⟨trivial, trivial⟩
  · rw [evalTyAppPreds_ownNoAddr]
    unfold evalOwnNoAddr evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true]
    dsimp only [TyApp.ofPoly] at hres_app ⊢
    rw [hres_app, hrl, htrs, hgp_unit]
    ipureintro; trivial

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Helper: `val_valid`, `concretizesPoly`, and `ownNoAddr` for `Pair` (`pairId`) over ANY
    oracle-chosen tuple layout `r_pair` when fields are valid `u32` integers `a, b`. -/
private theorem main_val_pair_facts
    {pc : ProgCtx X86_64}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (κ0 : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF))) (γt : LLBCThreadId)
    {r_pair : ResolvedTy}
    (hres_pair : κ0.resolvePoly? pairId false 64 = .ok r_pair)
    (harg_nil : κ0.tyArgs = []) (hc_nil : κ0.constArgs = []) (htr_nil : κ0.traitArgs = [])
    {a b : Int} (ha : scU32Int.canRepresent a = true) (hb : scU32Int.canRepresent b = true) :
    (⊢@{IProp GF} val_valid X86_64 pc.env (.Tuple [.Int a, .Int b]) r_pair.ty) ∧
    (⊢@{IProp GF} concretizesPoly κ0 pairId (.tuple [.int a, .int b]) (.Tuple [.Int a, .Int b])) ∧
    (⊢@{IProp GF} (evalTyAppPreds κ0 (TyApp.ofPoly κ0 pairId)).ownNoAddr γt (.tuple [.int a, .int b])) := by
  obtain ⟨sizedFields, head, hpair_ty, hlen2, hf2, _, _⟩ :=
    resolvePoly?_pair_inv hpoly hadts κ0 hres_pair
  have hgp_pair : getPolyTy? pc.bundle pairId = .ok (.Adt pairDeclId [] [] []) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hadt_pair : findAdt? pc.bundle pairDeclId = .ok pairAdtDecl := by
    rw [findAdt?_eq_of_eq hadts]; rfl
  have hgp_u32 : getPolyTy? pc.bundle u32Id = .ok (.Int scU32Int) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  obtain ⟨r_u32, hres_u32, hu32_ty⟩ := swap_resolvePoly?_u32Id hpoly κ0
  have hres_pair_app : TyApp.resolve? X86_64 pc κ0 (TyApp.ofPoly κ0 pairId) false 64 = .ok r_pair :=
    (TyApp.resolve?_ofPoly pc κ0 pairId false 64).trans hres_pair
  have hres_u32_app : TyApp.resolve? X86_64 pc κ0 (.poly u32Id [] [] []) false 64 = .ok r_u32 := by
    have hof : TyApp.ofPoly κ0 u32Id = .poly u32Id [] [] [] := by
      simp [TyApp.ofPoly, harg_nil, hc_nil, htr_nil]
    rw [← hof, TyApp.resolve?_ofPoly]
    exact hres_u32
  have hrl : TyApp.resolveList? X86_64 pc κ0 ((List.range κ0.tyArgs.length).map .base) true 64 = .ok [] := by
    simp [harg_nil, TyApp.resolveList?]; rfl
  have htrs : TyApp.resolveTraitArgs? X86_64 pc κ0 ((List.range κ0.traitArgs.length).map .clause) = .ok [] := by
    simp [htr_nil, TyApp.resolveTraitArgs?]; rfl
  have hrl_nil : TyApp.resolveList? X86_64 pc κ0 ([] : List TyApp) true 64 = .ok [] := rfl
  have htrs_nil : TyApp.resolveTraitArgs? X86_64 pc κ0 ([] : List (TraitArg TyApp)) = .ok [] := rfl
  have hvv : ⊢@{IProp GF} val_valid X86_64 pc.env (.Tuple [.Int a, .Int b]) r_pair.ty := by
    rw [hpair_ty]
    rcases sizedFields with _ | ⟨⟨o0, t0⟩, _ | ⟨⟨o1, t1⟩, _ | _⟩⟩
    · simp at hlen2
    · simp at hlen2
    · have ht0 : t0 = scU32Ty := hf2 (o0, t0) (by simp)
      have ht1 : t1 = scU32Ty := hf2 (o1, t1) (by simp)
      subst ht0 ht1
      unfold val_valid tuple_fields_valid
      dsimp only [scU32Ty]
      isplitr; · ipureintro; rfl
      isplitr
      · unfold val_valid; ipureintro; exact ha
      unfold tuple_fields_valid
      isplitr
      · unfold val_valid; ipureintro; exact hb
      unfold tuple_fields_valid
      exact @BIBase.Entails.rfl (IProp GF) _ _
    · simp at hlen2
  have hc_u32 : ∀ {x : Int}, scU32Int.canRepresent x = true →
      ⊢@{IProp GF} concretizesApp κ0 (.poly u32Id [] [] []) (.int x) (.Int x) 64 := by
    intro x hx
    unfold concretizesApp concretizesPolyApp
    simp only [TyApp.polyWith_true]
    rw [hres_u32_app, hrl_nil, htrs_nil, hgp_u32]
    iexists x
    ipureintro
    exact ⟨rfl, rfl, hx⟩
  have hna_u32 : ∀ {x : Int}, scU32Int.canRepresent x = true →
      ⊢@{IProp GF} evalOwnNoAddr κ0 (evalTyAppPreds κ0) (.poly u32Id [] [] []) γt (.int x) 64 := by
    intro x hx
    unfold evalOwnNoAddr evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true]
    rw [hres_u32_app, hrl_nil, htrs_nil, hgp_u32]
    iexists x; ipureintro; exact ⟨rfl, hx⟩
  have hsem_pair : (SemCtx.empty (T := X86_64) (GF := GF) (pc := pc)).adtEnv pairDeclId = none := rfl
  have hrc_nil : resolveConstsAndTraits X86_64 pc.bundle { tyArgs := [], constArgs := [], traitArgs := [] } [] [] 63 =
      Except.ok ([], []) := rfl
  have hrc_loc : resolveConstsAndTraitsLocal X86_64 pc.bundle { tyArgs := [], constArgs := [], traitArgs := [] } [] [] =
      Except.ok ([], []) := rfl
  refine ⟨hvv, ?_, ?_⟩
  · unfold concretizesPoly concretizesApp concretizesPolyApp
    simp only [TyApp.polyWith_true]
    dsimp only [TyApp.ofPoly] at hres_pair_app ⊢
    rw [hres_pair_app, hrl, htrs, hgp_pair]
    rw [harg_nil, hc_nil, htr_nil]
    dsimp only [List.range_zero, List.map_nil]
    rw [hadt_pair, hrc_nil]
    simp only [hsem_pair, pairAdtDecl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hpair_ty]
    rcases sizedFields with _ | ⟨⟨o0, t0⟩, _ | ⟨⟨o1, t1⟩, _ | _⟩⟩
    · simp at hlen2
    · simp at hlen2
    · simp only [List.map_cons, List.map_nil]
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      isplitr
      · unfold concretizesList
        isplitr; · exact hc_u32 ha
        unfold concretizesList
        isplitr; · exact hc_u32 hb
        unfold concretizesList
        exact @BIBase.Entails.rfl (IProp GF) _ _
      · rw [← hpair_ty]; exact hvv
    · simp at hlen2
  · rw [evalTyAppPreds_ownNoAddr]
    unfold evalOwnNoAddr evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true]
    dsimp only [TyApp.ofPoly] at hres_pair_app ⊢
    rw [hres_pair_app, hrl, htrs, hgp_pair]
    rw [harg_nil, hc_nil, htr_nil]
    dsimp only [List.range_zero, List.map_nil]
    rw [hadt_pair, hrc_loc]
    simp only [hsem_pair, pairAdtDecl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hpair_ty]
    rcases sizedFields with _ | ⟨⟨o0, t0⟩, _ | ⟨⟨o1, t1⟩, _ | _⟩⟩
    · simp at hlen2
    · simp at hlen2
    · simp only [List.map_cons, List.map_nil]
      isplitr; · ipureintro; rfl
      unfold evalOwnNoAddrList
      isplitr; · exact hna_u32 ha
      unfold evalOwnNoAddrList
      isplitr; · exact hna_u32 hb
      unfold evalOwnNoAddrList
      exact @BIBase.Entails.rfl (IProp GF) _ _
    · simp at hlen2

private theorem adeq_err_ne_ok {α : Type} {β : Prop} {e : String} {r : α}
    (h : (Except.error e : Except String α) = Except.ok r) : β :=
  nomatch h

private theorem adeq_if_throw_ok {α : Type} {c : Bool} {msg : String}
    {k : Except String α} {r : α}
    (h : (if c = true then
            match (throw msg : Except String Unit) with
            | Except.error err => Except.error err | Except.ok _ => k
          else k) = Except.ok r) :
    c = false ∧ k = Except.ok r := by
  cases c with
  | true =>
    dsimp only [↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h
    exact adeq_err_ne_ok h
  | false => exact ⟨rfl, h⟩

/-- Symbolic-fuel congruence for 1-arg non-alias `.Adt` `resolvePoly?` calls (avoids
    literal-`64` kernel reduction inside `MiniRust.Poly.resolvePoly?`). -/
private theorem resolvePoly?_adt_one_congr
    (bundle : PolyBundle) (env1 env2 : MonoEnv)
    {id1 id2 : PolyTyId} {declId : Nat} {tArg1 tArg2 : PolyTyId} {adt : PolyAdtDecl}
    (allowPo : Bool) (fuel' : Nat) (needSelfTrees needNicheTree : Bool)
    {rArg rRes : ResolvedTy}
    (hgp1 : getPolyTy? bundle id1 = .ok (.Adt declId [tArg1] [] []))
    (hgp2 : getPolyTy? bundle id2 = .ok (.Adt declId [tArg2] [] []))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hr1 : MiniRust.Poly.resolvePoly? X86_64 bundle env1 tArg1
        (allowPo || !adtUsesTypeVarByValue bundle adt 0) fuel'
        (needSelfTrees && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt 0 64 true) true = .ok rArg)
    (hr2 : MiniRust.Poly.resolvePoly? X86_64 bundle env2 tArg2
        (allowPo || !adtUsesTypeVarByValue bundle adt 0) fuel'
        (needSelfTrees && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt 0 64 true) true = .ok rArg)
    (hres2 : MiniRust.Poly.resolvePoly? X86_64 bundle env2 id2 allowPo (fuel' + 1) needSelfTrees needNicheTree = .ok rRes) :
    MiniRust.Poly.resolvePoly? X86_64 bundle env1 id1 allowPo (fuel' + 1) needSelfTrees needNicheTree = .ok rRes := by
  unfold MiniRust.Poly.resolvePoly? at hres2 ⊢
  rw [hgp1]
  rw [hgp2] at hres2
  dsimp only [bind, Except.bind] at hres2 ⊢
  rw [hadt] at hres2 ⊢
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil] at hres2 ⊢
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hres2 ⊢
  rw [hr1]
  rw [hr2] at hres2
  cases hkind : adt.kind with
  | Alias inner => exact absurd hkind (hnotAlias inner)
  | Struct _ | Enum _ | Union _ | Opaque =>
    rw [hkind] at hres2
    dsimp only [bind, Except.bind] at hres2 ⊢
    obtain ⟨hunp, hres2⟩ := adeq_if_throw_ok hres2
    rw [hunp]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases hlook : bundle.oracle.lookup? declId (List.map (fun x => x.ty) ([] ++ [rArg])) []
        (List.map (fun x => x.pointee) ([] ++ [rArg])) [] (List.map (fun x => x.isPointeeOnly) ([] ++ [rArg]))
        (normNicheTrees (List.map (fun x => x.nicheTree) ([] ++ [rArg])))
        (normDynAssocs (List.map (fun x => x.dynAssocs) ([] ++ [rArg])))
        (normDynAssocArgKeysList (List.map (fun x => x.dynAssocArgKeys) ([] ++ [rArg])))
        (List.map (fun x => x.dynAssocValKeys) ([] ++ [rArg])) (List.map (fun x => x.nominalKey) ([] ++ [rArg]))
        (normRawMarkers (List.map ResolvedTy.rawMarkersOpt ([] ++ [rArg]))) with
    | some entry =>
      rw [hlook] at hres2
      exact hres2
    | none =>
      rw [hlook] at hres2
      dsimp only [bind, Except.bind] at hres2
      obtain ⟨_, hres2⟩ := adeq_if_throw_ok hres2
      dsimp only [forIn, forIn', List.forIn', List.forIn'.loop,
        Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hres2
      by_cases hf61 : fuel' ≥ 61
      · simp only [hf61, ↓reduceIte] at hres2
        split at hres2 <;> first | exact adeq_err_ne_ok hres2 | (split at hres2 <;> exact adeq_err_ne_ok hres2)
      · simp only [hf61, ↓reduceIte] at hres2
        split at hres2 <;> exact adeq_err_ne_ok hres2

/-- Symbolic-fuel `u32Id` resolution independence from `allowPointeeOnly`, `fuel`, and tree flags. -/
private theorem resolvePoly?_u32_any_fuel
    (bundle : PolyBundle) (env : MonoEnv) (allowPo1 allowPo2 : Bool) (fuel1 fuel2 : Nat)
    (nst1 nnt1 nst2 nnt2 : Bool := true)
    (hgp : getPolyTy? bundle u32Id = .ok (.Int scU32Int)) :
    MiniRust.Poly.resolvePoly? X86_64 bundle env u32Id allowPo1 (fuel1 + 1) nst1 nnt1 =
      MiniRust.Poly.resolvePoly? X86_64 bundle env u32Id allowPo2 (fuel2 + 1) nst2 nnt2 := by
  unfold MiniRust.Poly.resolvePoly?
  rw [hgp]
  rfl

/-- Symbolic-fuel `u32Id` resolution independence from `env`, `allowPointeeOnly`, `fuel`, and tree flags. -/
private theorem resolvePoly?_u32_any_env
    (bundle : PolyBundle) (env1 env2 : MonoEnv) (allowPo1 allowPo2 : Bool) (fuel1 fuel2 : Nat)
    (nst1 nnt1 nst2 nnt2 : Bool := true)
    (hgp : getPolyTy? bundle u32Id = .ok (.Int scU32Int)) :
    MiniRust.Poly.resolvePoly? X86_64 bundle env1 u32Id allowPo1 (fuel1 + 1) nst1 nnt1 =
      MiniRust.Poly.resolvePoly? X86_64 bundle env2 u32Id allowPo2 (fuel2 + 1) nst2 nnt2 := by
  unfold MiniRust.Poly.resolvePoly?
  rw [hgp]
  rfl

/-- Symbolic-fuel `tv0Id` resolution when `tyArgs = [r_u32]` and `r_u32.isPointeeOnly = false`. -/
private theorem resolvePoly?_tv0_any_fuel
    (bundle : PolyBundle) (r_u32 : ResolvedTy) (hpo : r_u32.isPointeeOnly = false)
    (hnt : r_u32.nicheTree = .none) (hpt : r_u32.poTree = .plain)
    (allowPo : Bool) (fuel : Nat) (nst nnt : Bool := true)
    (hgp : getPolyTy? bundle tv0Id = .ok (.TypeVar 0 0)) :
    MiniRust.Poly.resolvePoly? X86_64 bundle { tyArgs := [r_u32], constArgs := [], traitArgs := [] }
        tv0Id allowPo (fuel + 1) nst nnt = .ok r_u32 := by
  unfold MiniRust.Poly.resolvePoly?
  rw [hgp]
  dsimp only [bind, Except.bind, Pure.pure, Except.pure]
  rcases r_u32
  simp only at hpo hnt hpt ⊢
  subst hnt hpt
  cases allowPo <;> cases nst <;> cases nnt <;> simp [hpo]

/-- Symbolic-fuel oracle lookup extraction for 1-arg non-alias `.Adt` `resolvePoly?`. -/
private theorem resolvePoly?_adt_one_lookup
    (bundle : PolyBundle) (env : MonoEnv)
    {id : PolyTyId} {declId : Nat} {tArg : PolyTyId} {adt : PolyAdtDecl}
    {rArg r : ResolvedTy} (fuel' : Nat) (nst nnt : Bool := true)
    (hgp : getPolyTy? bundle id = .ok (.Adt declId [tArg] [] []))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hrArg : MiniRust.Poly.resolvePoly? X86_64 bundle env tArg
      (false || !adtUsesTypeVarByValue bundle adt 0) fuel'
      (nst && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt 0 64 true) true = .ok rArg)
    (hres : MiniRust.Poly.resolvePoly? X86_64 bundle env id false (fuel' + 1) nst nnt = .ok r) :
    ∃ entry,
      bundle.oracle.lookup? declId [rArg.ty] [] [rArg.pointee] [] [rArg.isPointeeOnly]
        (normNicheTrees [rArg.nicheTree]) (normDynAssocs [rArg.dynAssocs])
        (normDynAssocArgKeysList [rArg.dynAssocArgKeys]) [rArg.dynAssocValKeys]
        [rArg.nominalKey] (normRawMarkers [rArg.rawMarkersOpt]) = some entry ∧
        entry.pointeeOnly = false ∧ entry.monoTy = r.ty ∧
        entry.pointeeInfo = some r.pointee ∧ r.isPointeeOnly = false := by
  have h0 := hres
  unfold MiniRust.Poly.resolvePoly? at h0
  rw [hgp] at h0
  dsimp only [bind, Except.bind] at h0
  rw [hadt] at h0
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil, List.nil_append] at h0
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at h0
  rw [hrArg] at h0
  simp only [List.map_cons, List.map_nil] at h0
  cases hkind : adt.kind with
  | Alias inner => exact absurd hkind (hnotAlias inner)
  | Struct _ | Enum _ | Union _ | Opaque =>
    rw [hkind] at h0
    dsimp only [bind, Except.bind] at h0
    obtain ⟨_, h0⟩ := adeq_if_throw_ok h0
    cases hlook : bundle.oracle.lookup? declId [rArg.ty] [] [rArg.pointee] [] [rArg.isPointeeOnly]
        (normNicheTrees [rArg.nicheTree]) (normDynAssocs [rArg.dynAssocs])
        (normDynAssocArgKeysList [rArg.dynAssocArgKeys]) [rArg.dynAssocValKeys]
        [rArg.nominalKey] (normRawMarkers [rArg.rawMarkersOpt]) with
    | none =>
      rw [hlook] at h0
      dsimp only [bind, Except.bind] at h0
      obtain ⟨_, h0⟩ := adeq_if_throw_ok h0
      dsimp only [forIn, forIn', List.forIn', List.forIn'.loop,
        Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h0
      by_cases hf61 : fuel' ≥ 61
      · simp only [hf61, ↓reduceIte] at h0
        split at h0 <;> first | exact adeq_err_ne_ok h0 | (split at h0 <;> exact adeq_err_ne_ok h0)
      · simp only [hf61, ↓reduceIte] at h0
        split at h0 <;> exact adeq_err_ne_ok h0
    | some entry =>
      rw [hlook] at h0
      dsimp only at h0
      cases hpo : entry.pointeeOnly with
      | true => simp [hpo, throw, throwThe, MonadExceptOf.throw] at h0
      | false =>
        simp only [hpo, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h0
        cases hpi : entry.pointeeInfo with
        | none => simp [hpi, throw, throwThe, MonadExceptOf.throw] at h0
        | some pi =>
          rw [hpi] at h0
          dsimp only [List.head?] at h0
          refine ⟨entry, rfl, hpo, ?_⟩
          cases hnst : nst
          · simp only [hnst, Bool.not_false, ↓reduceIte] at h0
            injection h0 with hr; rw [← hr]; exact ⟨rfl, hpi, rfl⟩
          · simp only [hnst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h0
            split at h0
            · split at h0
              · injection h0 with hr; rw [← hr]; exact ⟨rfl, hpi, rfl⟩
              · all_goals
                  try dsimp only at h0
                  try split at h0
                  all_goals (cases h0 <;> exact ⟨rfl, hpi, rfl⟩)
            · injection h0 with hr; rw [← hr]; exact ⟨rfl, hpi, rfl⟩

/-- Reverse of `resolvePoly?_adt_one_lookup`: re-evaluate a 1-arg non-alias `.Adt` at any fuel `fuel' + 1`. -/
private theorem resolvePoly?_adt_one_of_lookup
    (bundle : PolyBundle) (env : MonoEnv)
    {id : PolyTyId} {declId : Nat} {tArg : PolyTyId} {adt : PolyAdtDecl}
    {rArg : ResolvedTy} {entry : OracleEntry} (fuel' : Nat)
    (hgp : getPolyTy? bundle id = .ok (.Adt declId [tArg] [] []))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hrArg : MiniRust.Poly.resolvePoly? X86_64 bundle env tArg
      (false || !adtUsesTypeVarByValue bundle adt 0) fuel'
      (false && bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt 0 64 true) true = .ok rArg)
    (hlook : bundle.oracle.lookup? declId [rArg.ty] [] [rArg.pointee] [] [rArg.isPointeeOnly]
        (normNicheTrees [rArg.nicheTree]) (normDynAssocs [rArg.dynAssocs])
        (normDynAssocArgKeysList [rArg.dynAssocArgKeys]) [rArg.dynAssocValKeys]
        [rArg.nominalKey] (normRawMarkers [rArg.rawMarkersOpt]) = some entry)
    (hpo : entry.pointeeOnly = false)
    {pi : PointeeInfo}
    (hpi : entry.pointeeInfo = some pi)
    (hunp : Bool.and (Bool.and (!adt.isPhantomPinned) (!adt.isUnsafePinned))
      (Bool.or (Bool.or (adt.unpinRule == .Unknown) (adt.unsafeUnpinRule == .Unknown))
        (Bool.and (!(match adt.kind with | .Opaque | .Alias _ => true | _ => false))
          (adt.freezeRule == .Unknown))) = false := by rfl) :
    ∃ r : ResolvedTy,
      MiniRust.Poly.resolvePoly? X86_64 bundle env id false (fuel' + 1) false false = .ok r ∧
      r.ty = entry.monoTy ∧ r.pointee = pi ∧ r.isPointeeOnly = false := by
  unfold MiniRust.Poly.resolvePoly?
  rw [hgp]
  dsimp only [bind, Except.bind]
  rw [hadt]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil, List.nil_append]
  dsimp only [bind, Except.bind, Pure.pure, Except.pure]
  rw [hrArg]
  simp only [List.map_cons, List.map_nil]
  have hunp' := hunp
  cases hkind : adt.kind with
  | Alias inner => exact absurd hkind (hnotAlias inner)
  | Struct _ | Enum _ | Union _ | Opaque =>
    rw [hkind] at hunp'
    dsimp only [bind, Except.bind] at hunp' ⊢
    rw [hunp']
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hlook]
    simp only [hpo, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpi, Bool.not_false]
    exact ⟨_, rfl, rfl, rfl, rfl⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Helper: `κ_opt.resolvePoly? optTv0Id false 64 = κ0.resolvePoly? optU32Id false 64`
    when `κ_opt.monoEnv = { tyArgs := [r_u32], constArgs := [], traitArgs := [] }`. -/
private theorem main_resolve_opt_eq
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (κ0 κ_opt : InstCtx X86_64 GF pc sem) (r_u32 r_opt : ResolvedTy)
    (hres_u32 : κ0.resolvePoly? u32Id false 64 = .ok r_u32)
    (hmono : κ_opt.monoEnv = { tyArgs := [r_u32], constArgs := [], traitArgs := [] })
    (hres_opt : κ0.resolvePoly? optU32Id false 64 = .ok r_opt) :
    κ_opt.resolvePoly? optTv0Id false 64 = .ok r_opt := by
  have hgp_7 : getPolyTy? pc.bundle optTv0Id = .ok (.Adt optDeclId [0] [] []) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hgp_9 : getPolyTy? pc.bundle optU32Id = .ok (.Adt optDeclId [3] [] []) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hadt_opt : findAdt? pc.bundle optDeclId = .ok optAdtDecl := by
    rw [findAdt?_eq_of_eq hadts]; rfl
  have hgp_0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hgp_3 : getPolyTy? pc.bundle u32Id = .ok (.Int scU32Int) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hpo_u32 : r_u32.isPointeeOnly = false ∧ r_u32.nicheTree = .none ∧ r_u32.poTree = .plain := by
    have h0 := hres_u32
    unfold InstCtx.resolvePoly? at h0
    rw [resolvePoly?_u32_any_fuel pc.bundle κ0.monoEnv false false 63 0 (hgp := hgp_3)] at h0
    unfold MiniRust.Poly.resolvePoly? at h0
    rw [hgp_3] at h0
    dsimp only [bind, Except.bind] at h0
    injection h0 with hr; rw [← hr]; exact ⟨rfl, rfl, rfl⟩
  have h_u32_any : ∀ allowPo nst nnt : Bool,
      MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv 3 allowPo 63 nst nnt = .ok r_u32 := by
    intro allowPo nst nnt
    have h0 := hres_u32
    unfold InstCtx.resolvePoly? at h0
    change MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv u32Id allowPo 63 nst nnt = .ok r_u32
    rw [resolvePoly?_u32_any_fuel pc.bundle κ0.monoEnv allowPo false 62 63 nst nnt true true hgp_3]
    exact h0
  have h_tv0_any : ∀ allowPo nst nnt : Bool,
      MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_opt.monoEnv 0 allowPo 63 nst nnt = .ok r_u32 := by
    intro allowPo nst nnt
    rw [hmono]
    exact resolvePoly?_tv0_any_fuel pc.bundle r_u32 hpo_u32.1 hpo_u32.2.1 hpo_u32.2.2 allowPo 62 nst nnt hgp_0
  unfold InstCtx.resolvePoly?
  exact resolvePoly?_adt_one_congr pc.bundle κ_opt.monoEnv κ0.monoEnv false 63 true true hgp_7 hgp_9
    hadt_opt (by intro _ h; simp [optAdtDecl] at h) (h_tv0_any _ _ _) (h_u32_any _ _ _) hres_opt

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Exact `rTys := [r_u32]` enum inversion for `MyOption<u32>` (`optU32Id` in `κ0`, or
    `optTv0Id` in `κ_opt`) directly from `hres_opt` + `pc.oracleValid`. -/
private theorem main_opt_enum_inv_rU32
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (κ0 : InstCtx X86_64 GF pc sem) {r_u32 r_opt : ResolvedTy}
    (hres_u32 : κ0.resolvePoly? u32Id false 64 = .ok r_u32)
    (hres_opt : κ0.resolvePoly? optU32Id false 64 = .ok r_opt) :
    ∃ (vmap : SpecMap Int Variant) (discTy : IntType) (disc : Discriminator)
      (size : Size) (align : Align) (var : Variant) (vSized : List (Offset × MiniRust.Ty))
      (vHead : TupleHeadLayout),
      r_opt.ty = .Enum vmap discTy disc size align ∧
      vmap.get 1 = some var ∧
      var.ty = .Tuple vSized vHead none ∧
      vSized.length = 1 ∧
      (∃ o0, vSized = [(o0, r_u32.ty)]) ∧
      r_opt.pointee.layout = .Sized size align := by
  have hgp_opt : getPolyTy? pc.bundle optU32Id = .ok (.Adt optDeclId [3] [] []) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hadt_opt : findAdt? pc.bundle optDeclId = .ok optAdtDecl := by
    rw [findAdt?_eq_of_eq hadts]; rfl
  have hgp_0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hgp_3 : getPolyTy? pc.bundle u32Id = .ok (.Int scU32Int) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have h_u32_any : ∀ allowPo nst nnt : Bool,
      MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv 3 allowPo 63 nst nnt = .ok r_u32 := by
    intro allowPo nst nnt
    have h0 := hres_u32
    unfold InstCtx.resolvePoly? at h0
    change MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv u32Id allowPo 63 nst nnt = .ok r_u32
    rw [resolvePoly?_u32_any_fuel pc.bundle κ0.monoEnv allowPo false 62 63 nst nnt true true hgp_3]
    exact h0
  obtain ⟨rTys', mConsts', rTraits', rVariants, vmap, discTy, disc, size, align,
      _, hmvars, hty, _, _, hpl, _, _, hvars, _, _, _, _, _, _,
      rCallerTys, rCallerTraits, hrcTys, hlen_eq, hmap_ty, _⟩ :=
    resolvePoly?_enum_inv pc.oracleValid pc.polyTysWf κ0.monoEnvWf hgp_opt hadt_opt
      rfl rfl (pc.oracleExact optDeclId) hres_opt
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil,
    bind, Except.bind, Pure.pure, Except.pure, h_u32_any] at hrcTys
  cases hrcTys
  rcases rTys' with _ | ⟨r0, _ | _⟩
  · simp at hlen_eq
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap_ty
    simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, Pure.pure, Except.pure] at hmvars
    cases hrv : MiniRust.Poly.resolvePoly? X86_64 pc.bundle.withFreshClosures
        { tyArgs := [r0], constArgs := mConsts', traitArgs := rTraits' } tv0Id with
    | error _ => rw [hrv] at hmvars; simp at hmvars
    | ok rv =>
      rw [hrv] at hmvars
      simp only [Except.ok.injEq] at hmvars
      have hrv_ty : rv.ty = r0.ty := by
        unfold MiniRust.Poly.resolvePoly? at hrv
        rw [show getPolyTy? pc.bundle.withFreshClosures tv0Id = .ok (.TypeVar 0 0) from hgp_0] at hrv
        dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hrv
        simp only [List.getElem?_cons_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hrv
        split at hrv
        · simp [throw, throwThe, MonadExceptOf.throw] at hrv
        · injection hrv with hr; rw [← hr]
      rw [← hmvars] at hvars
      obtain ⟨var, vSized, vHead, hvget, hvty, _, _, hvlen, hvf, _⟩ := hvars 1 [rv] (by simp)
      rcases vSized with _ | ⟨⟨o0, t0⟩, _ | _⟩
      · simp at hvlen
      · have ht0 : t0 = r_u32.ty := (hvf 0 (by simp) (by simp)).trans (hrv_ty.trans hmap_ty)
        subst ht0
        exact ⟨vmap, discTy, disc, size, align, var, [(o0, r_u32.ty)], vHead, hty, hvget, hvty, rfl, ⟨o0, rfl⟩, hpl⟩
      · simp at hvlen
  · simp at hlen_eq

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Helper: `val_valid`, `concretizesPoly`, and `ownNoAddr` for `MyOption<u32>` (`Some(42)` =
    `.variant 1 [.int 42]`) over ANY oracle-chosen enum representation `r_opt`. -/
private theorem main_val_optU32_facts
    {pc : ProgCtx X86_64}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (κ0 : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF))) (γt : LLBCThreadId)
    {r_opt : ResolvedTy}
    (hres_opt : κ0.resolvePoly? optU32Id false 64 = .ok r_opt)
    (harg_nil : κ0.tyArgs = []) (hc_nil : κ0.constArgs = []) (htr_nil : κ0.traitArgs = []) :
    (⊢@{IProp GF} val_valid X86_64 pc.env (.Variant 1 (.Tuple [.Int 42])) r_opt.ty) ∧
    (⊢@{IProp GF} concretizesPoly κ0 optU32Id (.variant 1 [.int 42]) (.Variant 1 (.Tuple [.Int 42]))) ∧
    (⊢@{IProp GF} (evalTyAppPreds κ0 (TyApp.ofPoly κ0 optU32Id)).ownNoAddr γt (.variant 1 [.int 42])) := by
  have hgp_opt : getPolyTy? pc.bundle optU32Id = .ok (.Adt optDeclId [3] [] []) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hadt_opt : findAdt? pc.bundle optDeclId = .ok optAdtDecl := by
    rw [findAdt?_eq_of_eq hadts]; rfl
  have hgp_u32 : getPolyTy? pc.bundle u32Id = .ok (.Int scU32Int) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  obtain ⟨r_u32, hres_u32, hu32_ty⟩ := swap_resolvePoly?_u32Id hpoly κ0
  obtain ⟨vmap, discTy, disc, size, align, var, vSized, vHead, hty, hvget, hvty, _, ⟨vo0, hvs⟩, _⟩ :=
    main_opt_enum_inv_rU32 hpoly hadts κ0 hres_u32 hres_opt
  subst hvs; rw [hu32_ty] at hvty
  have h42 : scU32Int.canRepresent 42 = true := by decide
  have hvv : ⊢@{IProp GF} val_valid X86_64 pc.env (.Variant 1 (.Tuple [.Int 42])) r_opt.ty := by
    rw [hty]
    unfold val_valid
    dsimp only
    rw [hvget]
    cases var with
    | mk vty vtagger =>
      dsimp only at hvty ⊢
      rw [hvty]
      unfold val_valid tuple_fields_valid
      dsimp only [scU32Ty]
      isplitr; · ipureintro; rfl
      isplitr
      · unfold val_valid; ipureintro; exact h42
      unfold tuple_fields_valid
      exact @BIBase.Entails.rfl (IProp GF) _ _
  have hres_opt_app : TyApp.resolve? X86_64 pc κ0 (TyApp.ofPoly κ0 optU32Id) false 64 = .ok r_opt :=
    (TyApp.resolve?_ofPoly pc κ0 optU32Id false 64).trans hres_opt
  have hrl : TyApp.resolveList? X86_64 pc κ0 ((List.range κ0.tyArgs.length).map .base) true 64 = .ok [] := by
    simp [harg_nil, TyApp.resolveList?]; rfl
  have htrs : TyApp.resolveTraitArgs? X86_64 pc κ0 ((List.range κ0.traitArgs.length).map .clause) = .ok [] := by
    simp [htr_nil, TyApp.resolveTraitArgs?]; rfl
  have hof_u32 : TyApp.ofPoly κ0 u32Id = .poly u32Id [] [] [] := by
    simp [TyApp.ofPoly, harg_nil, hc_nil, htr_nil]
  have hres_sub_u32 : TyApp.resolve? X86_64 pc κ0 (.poly u32Id [] [] []) false 64 = .ok r_u32 := by
    rw [← hof_u32, TyApp.resolve?_ofPoly pc κ0 u32Id false 64]; exact hres_u32
  have hres_u32_po : TyApp.resolve? X86_64 pc κ0 (.poly u32Id [] [] []) true 64 = .ok r_u32 := by
    rw [← hof_u32, TyApp.resolve?_ofPoly pc κ0 u32Id true 64]
    exact resolvePoly?_allowPo_mono 64 κ0.monoEnv u32Id false r_u32 hres_u32
  have hgp_0 : getPolyTy? pc.bundle 0 = .ok (.TypeVar 0 0) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hgp_3 : getPolyTy? pc.bundle 3 = .ok (.Int scU32Int) := hgp_u32
  have hgp_tv0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0) := hgp_0
  have hrl_1 : TyApp.resolveList? X86_64 pc κ0 [.poly u32Id [] [] []] true 64 = .ok [r_u32] := by
    simp [TyApp.resolveList?, hres_u32_po]; rfl
  have hpo_u32 : r_u32.isPointeeOnly = false := by
    have h0 := hres_u32
    unfold InstCtx.resolvePoly? at h0; unfold MiniRust.Poly.resolvePoly? at h0
    rw [hgp_u32] at h0; dsimp only [bind, Except.bind] at h0
    injection h0 with hr; rw [← hr]
  have hres_tv0_sub :
      TyApp.resolve? X86_64 pc κ0 (.poly tv0Id [.poly u32Id [] [] []] [] []) false 64 = .ok r_u32 := by
    unfold TyApp.resolve?
    rw [hrl_1, show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl]
    simp only [bind, Except.bind]
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp_tv0]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rcases r_u32; simp only at hpo_u32 ⊢; simp [hpo_u32]
  have hsem_opt : (SemCtx.empty (T := X86_64) (GF := GF) (pc := pc)).adtEnv optDeclId = none := rfl
  have hrc_nil : resolveConstsAndTraits X86_64 pc.bundle { tyArgs := [], constArgs := [], traitArgs := [] } [] [] 63 =
      Except.ok ([], []) := rfl
  have hrc_loc : resolveConstsAndTraitsLocal X86_64 pc.bundle { tyArgs := [], constArgs := [], traitArgs := [] } [] [] =
      Except.ok ([], []) := rfl
  have hbt_nil0 : buildTraitArgs pc.bundle ([] : List TyApp) [] ([] : List (TraitArg TyApp)) [] [] = [] := rfl
  have hres_u32_any : ∀ allowPo nst nnt : Bool,
      MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv 3 allowPo 63 nst nnt = .ok r_u32 := by
    intro allowPo nst nnt
    have h0 := hres_u32
    unfold InstCtx.resolvePoly? at h0
    change MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv u32Id allowPo 63 nst nnt = .ok r_u32
    rw [resolvePoly?_u32_any_fuel pc.bundle κ0.monoEnv allowPo false 62 63 nst nnt true true hgp_u32]
    exact h0
  have hres_sub_u32_b : ∀ b : Bool,
      TyApp.resolve? X86_64 pc κ0 (.polyWith b u32Id [] [] []) false 64 = .ok r_u32 := by
    intro b
    rw [TyApp.resolve?_polyWith pc κ0 b u32Id [] [] [] false 64]
    rw [show TyApp.resolveList? X86_64 pc κ0 ([] : List TyApp) true 64 = .ok [] from rfl,
      show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl]
    dsimp only [bind, Except.bind]
    rw [resolvePoly?_u32_any_env pc.bundle _ κ0.monoEnv false false 63 63 b true true true hgp_u32]
    exact hres_u32
  have hres_u32_po_b : ∀ b : Bool,
      TyApp.resolve? X86_64 pc κ0 (.polyWith b u32Id [] [] []) true 64 = .ok r_u32 := by
    intro b
    rw [TyApp.resolve?_polyWith pc κ0 b u32Id [] [] [] true 64]
    rw [show TyApp.resolveList? X86_64 pc κ0 ([] : List TyApp) true 64 = .ok [] from rfl,
      show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl]
    dsimp only [bind, Except.bind]
    rw [resolvePoly?_u32_any_env pc.bundle _ κ0.monoEnv true false 63 63 b true true true hgp_u32]
    exact hres_u32
  have hrl_1_b : ∀ b : Bool,
      TyApp.resolveList? X86_64 pc κ0 [.polyWith b u32Id [] [] []] true 64 = .ok [r_u32] := by
    intro b
    simp [TyApp.resolveList?, hres_u32_po_b b]; rfl
  have hres_tv0_sub_b : ∀ b : Bool,
      TyApp.resolve? X86_64 pc κ0 (.poly tv0Id [.polyWith b u32Id [] [] []] [] []) false 64 = .ok r_u32 := by
    intro b
    unfold TyApp.resolve?
    rw [hrl_1_b b, show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl]
    simp only [bind, Except.bind]
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp_tv0]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rcases r_u32; simp only at hpo_u32 ⊢; simp [hpo_u32]
  refine ⟨hvv, ?_, ?_⟩
  · unfold concretizesPoly concretizesApp concretizesPolyApp
    simp only [TyApp.polyWith_true]
    dsimp only [TyApp.ofPoly] at hres_opt_app ⊢
    rw [hres_opt_app, hrl, htrs, hgp_opt]
    rw [harg_nil, hc_nil, htr_nil]
    dsimp only [List.range_zero, List.map_nil]
    rw [hadt_opt, hrc_nil]
    simp only [hsem_opt, optAdtDecl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hty]
    simp only [hvget, beq_self_eq_true, ↓reduceIte, List.find?]
    rw [show ((0 : Int) == 1) = false from rfl]
    dsimp only
    simp only [mkAdtSubApps, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      List.length_nil, List.range_zero, hbt_nil0]
    dsimp only [u32Id, tv0Id] at hres_tv0_sub_b hrl_1_b hres_sub_u32_b ⊢
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · unfold concretizesList
      isplitr
      · unfold concretizesApp concretizesPolyApp
        simp only [TyApp.polyWith_true]
        rw [hres_tv0_sub_b _, hrl_1_b _, show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl, hgp_0]
        dsimp only [bind, Except.bind]
        simp only [beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero]
        rw [concretizesApp_polyWith]
        unfold concretizesPolyApp
        rw [hres_sub_u32_b _, show TyApp.resolveList? X86_64 pc κ0 ([] : List TyApp) true 64 = .ok [] from rfl,
          show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl, hgp_3]
        iexists 42
        ipureintro; exact ⟨rfl, rfl, h42⟩
      · unfold concretizesList
        exact @BIBase.Entails.rfl (IProp GF) _ _
    · rw [← hty]; exact hvv
  · rw [evalTyAppPreds_ownNoAddr]
    unfold evalOwnNoAddr evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true]
    dsimp only [TyApp.ofPoly] at hres_opt_app ⊢
    rw [hres_opt_app, hrl, htrs, hgp_opt]
    rw [harg_nil, hc_nil, htr_nil]
    dsimp only [List.range_zero, List.map_nil]
    rw [hadt_opt, hrc_loc]
    simp only [hsem_opt, optAdtDecl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hty]
    simp only [hvget, List.find?]
    rw [show ((0 : Int) == 1) = false from rfl, show ((1 : Int) == 1) = true from rfl]
    dsimp only
    simp only [mkAdtSubApps, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      List.length_nil, List.range_zero, hbt_nil0]
    dsimp only [u32Id, tv0Id] at hres_tv0_sub_b hrl_1_b hres_sub_u32_b ⊢
    isplitr; · ipureintro; rfl
    unfold evalOwnNoAddrList
    isplitr
    · unfold evalOwnNoAddr evalOwnNoAddrPoly
      simp only [TyApp.polyWith_true]
      rw [hres_tv0_sub_b _, hrl_1_b _, show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl, hgp_0]
      dsimp only [bind, Except.bind]
      simp only [beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero]
      rw [evalOwnNoAddr_polyWith]
      unfold evalOwnNoAddrPoly
      rw [hres_sub_u32_b _, show TyApp.resolveList? X86_64 pc κ0 ([] : List TyApp) true 64 = .ok [] from rfl,
        show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl, hgp_3]
      iexists 42; ipureintro; exact ⟨rfl, h42⟩
    · unfold evalOwnNoAddrList
      exact @BIBase.Entails.rfl (IProp GF) _ _

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Helper: transport `ownValPlace κ0 γt p optU32Id (.variant 1 [.int 42])` directly into
    `ownValPlace κ_opt γt p optTv0Id (.variant 1 [.int 42])`. -/
private theorem main_optU32_to_optTv0_ownValPlace
    {pc : ProgCtx X86_64}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (κ0 : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF))) (γt : LLBCThreadId)
    (p : MrPlace) {r_u32 r_opt : ResolvedTy}
    (hres_u32 : κ0.resolvePoly? u32Id false 64 = .ok r_u32)
    (hres_opt : κ0.resolvePoly? optU32Id false 64 = .ok r_opt)
    (harg_nil : κ0.tyArgs = []) (hc_nil : κ0.constArgs = []) (htr_nil : κ0.traitArgs = []) :
    let hresList : [u32Id].mapM (fun pty => κ0.resolvePoly? pty false 64) = .ok [r_u32] := by
      rw [List.mapM_cons, List.mapM_nil, hres_u32]; rfl
    let hshList : ∀ pty ∈ [u32Id], ShareablePoly κ0 pty := fun pty hp => by
      simp only [List.mem_singleton] at hp; subst hp; exact u32Id_shareable hpoly κ0
    let κ_opt := buildCalleeInstCtx hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty
      SemCtxShareWf.empty κ0 [u32Id] [r_u32] hresList hshList [] []
    ownValPlace κ0 γt p optU32Id (.variant 1 [.int 42]) ⊢@{IProp GF}
      ownValPlace κ_opt γt p optTv0Id (.variant 1 [.int 42]) := by
  intro hresList hshList κ_opt
  have hgp_opt7 : getPolyTy? pc.bundle optTv0Id = .ok (.Adt optDeclId [0] [] []) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hadt_opt : findAdt? pc.bundle optDeclId = .ok optAdtDecl := by
    rw [findAdt?_eq_of_eq hadts]; rfl
  have hgp_0 : getPolyTy? pc.bundle 0 = .ok (.TypeVar 0 0) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hgp_tv0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0) := hgp_0
  have hgp_u32 : getPolyTy? pc.bundle u32Id = .ok (.Int scU32Int) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  obtain ⟨r_u32', hres_u32', hu32_ty'⟩ := swap_resolvePoly?_u32Id hpoly κ0
  have hu32_ty : r_u32.ty = scU32Ty := by
    rw [hres_u32] at hres_u32'; cases hres_u32'; exact hu32_ty'
  obtain ⟨vmap, discTy, disc, size, align, var, vSized, vHead, hty, hvget, _, _, _, hopt_pt⟩ :=
    main_opt_enum_inv_rU32 hpoly hadts κ0 hres_u32 hres_opt
  have hnoAliasList : ∀ pty ∈ [u32Id], TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ0 pty) 0 = true := by
    intro pty hp; simp only [List.mem_singleton] at hp; subst hp
    unfold TyApp.aliasDepthLe; dsimp only [TyApp.ofPoly]; rw [hgp_u32]
  have hdepthOpt : TyApp.evalAliasDepthLe pc.bundle
      (.poly optTv0Id ((List.range [u32Id].length).map .base) [] []) 0
      (fun id => ((SemCtx.empty (T := X86_64) (GF := GF) (pc := pc)).adtEnv id).map (·.isContractive)) = true := by
    unfold TyApp.evalAliasDepthLe
    rw [hgp_opt7]
    dsimp only
    rw [hadt_opt]
    rw [show ((SemCtx.empty (T := X86_64) (GF := GF) (pc := pc)).adtEnv optDeclId).map (·.isContractive) = none from rfl]
    simp only [optAdtDecl, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      List.all_cons, List.all_nil, Bool.and_true]
    unfold TyApp.evalAliasDepthLe
    rw [hgp_tv0]
    simp only [beq_self_eq_true, ↓reduceIte]
    split
    · rename_i harg
      injection harg with harg; rw [← harg]
      unfold TyApp.evalAliasDepthLe
      rw [hgp_0]
      simp only [beq_self_eq_true, ↓reduceIte]
      split
      · rename_i harg2
        injection harg2 with harg2; rw [← harg2]
        unfold TyApp.evalAliasDepthLe; rfl
      · rename_i harg2
        simp [List.length_cons, List.length_nil, List.range_one] at harg2
    · rename_i harg
      simp [List.map_cons] at harg
  have h_tr := buildCalleeInstCtx_ownValPlace_transport_noTraits hFuel SemCtxPredsWf.empty
    SemCtxOwnValWf.empty SemCtxShareWf.empty κ0 [u32Id] [r_u32] hresList hshList [] hnoAliasList
    optTv0Id hdepthOpt γt p (.variant 1 [.int 42])
  have hof_u32 : TyApp.ofPoly κ0 u32Id = .poly u32Id [] [] [] := by
    simp [TyApp.ofPoly, harg_nil, hc_nil, htr_nil]
  have hres_u32_po :
      TyApp.resolve? X86_64 pc κ0 (.poly u32Id [] [] []) true 64 = .ok r_u32 := by
    rw [← hof_u32, TyApp.resolve?_ofPoly pc κ0 u32Id true 64]
    exact resolvePoly?_allowPo_mono 64 κ0.monoEnv u32Id false r_u32 hres_u32
  have hrl_sub : TyApp.resolveList? X86_64 pc κ0 [.poly u32Id [] [] []] true 64 = .ok [r_u32] := by
    simp [TyApp.resolveList?, hres_u32_po]; rfl
  have hpo_u32 : r_u32.isPointeeOnly = false ∧ r_u32.nicheTree = .none ∧ r_u32.poTree = .plain := by
    have h0 := hres_u32
    unfold InstCtx.resolvePoly? at h0
    rw [resolvePoly?_u32_any_fuel pc.bundle κ0.monoEnv false false 63 0 (hgp := hgp_u32)] at h0
    unfold MiniRust.Poly.resolvePoly? at h0
    rw [hgp_u32] at h0; dsimp only [bind, Except.bind] at h0
    injection h0 with hr; rw [← hr]; exact ⟨rfl, rfl, rfl⟩
  have hres_u32_any : ∀ allowPo nst nnt : Bool,
      MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv 3 allowPo 63 nst nnt = .ok r_u32 := by
    intro allowPo nst nnt
    have h0 := hres_u32
    unfold InstCtx.resolvePoly? at h0
    change MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv u32Id allowPo 63 nst nnt = .ok r_u32
    rw [resolvePoly?_u32_any_fuel pc.bundle κ0.monoEnv allowPo false 62 63 nst nnt true true hgp_u32]
    exact h0
  have hres_sub_app : TyApp.resolve? X86_64 pc κ0 (.poly optTv0Id [.poly u32Id [] [] []] [] []) false 64 = .ok r_opt := by
    unfold TyApp.resolve?
    rw [hrl_sub, show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl]
    simp only [bind, Except.bind]
    have hgp_opt9 : getPolyTy? pc.bundle optU32Id = .ok (.Adt optDeclId [3] [] []) := by
      rw [getPolyTy?_eq_of_eq hpoly]; rfl
    have h_tv0_any : ∀ allowPo nst nnt : Bool,
        MiniRust.Poly.resolvePoly? X86_64 pc.bundle { tyArgs := [r_u32], constArgs := [], traitArgs := [] }
          0 allowPo 63 nst nnt = .ok r_u32 :=
      fun allowPo nst nnt =>
        resolvePoly?_tv0_any_fuel pc.bundle r_u32 hpo_u32.1 hpo_u32.2.1 hpo_u32.2.2 allowPo 62 nst nnt hgp_0
    exact resolvePoly?_adt_one_congr pc.bundle _ κ0.monoEnv false 63 true true hgp_opt7 hgp_opt9 hadt_opt
      (by intro _ h; simp [optAdtDecl] at h) (h_tv0_any _ _ _) (hres_u32_any _ _ _) hres_opt
  have hrl_inner_b : ∀ b : Bool,
      TyApp.resolveList? X86_64 pc κ0 [TyApp.polyWith b 0 [.poly u32Id [] [] []] [] []] true 64 = .ok [r_u32] := by
    intro b
    have hi : TyApp.resolve? X86_64 pc κ0 (TyApp.polyWith b 0 [.poly u32Id [] [] []] [] []) true 64 = .ok r_u32 := by
      rw [TyApp.resolve?_polyWith pc κ0 b 0 [.poly u32Id [] [] []] [] [] true 64,
        hrl_sub, show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl]
      simp only [bind, Except.bind]
      exact resolvePoly?_tv0_any_fuel pc.bundle r_u32 hpo_u32.1 hpo_u32.2.1 hpo_u32.2.2 true 63 b true hgp_0
    simp [TyApp.resolveList?, hi]; rfl
  have hres_inner_b : ∀ b : Bool,
      TyApp.resolve? X86_64 pc κ0 (TyApp.poly 0 [TyApp.polyWith b 0 [.poly u32Id [] [] []] [] []] [] []) false 64 = .ok r_u32 := by
    intro b
    unfold TyApp.resolve?
    rw [hrl_inner_b b, show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl]
    simp only [bind, Except.bind]
    exact resolvePoly?_tv0_any_fuel pc.bundle r_u32 hpo_u32.1 hpo_u32.2.1 hpo_u32.2.2 false 63 true true hgp_0
  have hres_inner1_b : ∀ b : Bool,
      TyApp.resolve? X86_64 pc κ0 (TyApp.polyWith b 0 [.poly u32Id [] [] []] [] []) false 64 = .ok r_u32 := by
    intro b
    rw [TyApp.resolve?_polyWith pc κ0 b 0 [.poly u32Id [] [] []] [] [] false 64,
      hrl_sub, show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl]
    simp only [bind, Except.bind]
    exact resolvePoly?_tv0_any_fuel pc.bundle r_u32 hpo_u32.1 hpo_u32.2.1 hpo_u32.2.2 false 63 b true hgp_0
  have hres_u32_app : TyApp.resolve? X86_64 pc κ0 (.poly u32Id [] [] []) false 64 = .ok r_u32 := by
    rw [← hof_u32, TyApp.resolve?_ofPoly]; exact hres_u32
  have hres_u32_po_b : ∀ b : Bool,
      TyApp.resolve? X86_64 pc κ0 (.polyWith b u32Id [] [] []) true 64 = .ok r_u32 := by
    intro b
    rw [TyApp.resolve?_polyWith pc κ0 b u32Id [] [] [] true 64,
      show TyApp.resolveList? X86_64 pc κ0 ([] : List TyApp) true 64 = .ok [] from rfl,
      show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl]
    dsimp only [bind, Except.bind]
    rw [resolvePoly?_u32_any_env pc.bundle _ κ0.monoEnv true false 63 63 b true true true hgp_u32]
    exact hres_u32
  have hres_u32_app_b : ∀ b : Bool,
      TyApp.resolve? X86_64 pc κ0 (.polyWith b u32Id [] [] []) false 64 = .ok r_u32 := by
    intro b
    rw [TyApp.resolve?_polyWith pc κ0 b u32Id [] [] [] false 64,
      show TyApp.resolveList? X86_64 pc κ0 ([] : List TyApp) true 64 = .ok [] from rfl,
      show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl]
    dsimp only [bind, Except.bind]
    rw [resolvePoly?_u32_any_env pc.bundle _ κ0.monoEnv false false 63 63 b true true true hgp_u32]
    exact hres_u32
  have hrl_sub_b : ∀ b : Bool,
      TyApp.resolveList? X86_64 pc κ0 [.polyWith b u32Id [] [] []] true 64 = .ok [r_u32] := by
    intro b
    simp [TyApp.resolveList?, hres_u32_po_b b]; rfl
  have hres_tv0_app_b : ∀ b : Bool,
      TyApp.resolve? X86_64 pc κ0 (TyApp.poly 0 [.polyWith b u32Id [] [] []] [] []) false 64 = .ok r_u32 := by
    intro b
    unfold TyApp.resolve?
    rw [hrl_sub_b b, show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl]
    simp only [bind, Except.bind]
    exact resolvePoly?_tv0_any_fuel pc.bundle r_u32 hpo_u32.1 hpo_u32.2.1 hpo_u32.2.2 false 63 true true hgp_0
  have h42 : scU32Int.canRepresent 42 = true := by decide
  have hsem_opt : (SemCtx.empty (T := X86_64) (GF := GF) (pc := pc)).adtEnv optDeclId = none := rfl
  have hrc_sub : resolveConstsAndTraits X86_64 pc.bundle { tyArgs := [r_u32], constArgs := [], traitArgs := [] } [] [] 63 =
      Except.ok ([], []) := rfl
  have hrc_sub_loc : resolveConstsAndTraitsLocal X86_64 pc.bundle { tyArgs := [r_u32], constArgs := [], traitArgs := [] } [] [] =
      Except.ok ([], []) := rfl
  have hrc_nil : resolveConstsAndTraits X86_64 pc.bundle { tyArgs := [], constArgs := [], traitArgs := [] } [] [] 63 =
      Except.ok ([], []) := rfl
  have hbt_nil : buildTraitArgs pc.bundle [TyApp.poly u32Id [] [] []] [] [] [] [] = [] := rfl
  have hbt_nil0 : buildTraitArgs pc.bundle ([] : List TyApp) [] ([] : List (TraitArg TyApp)) [] [] = [] := rfl
  have h_sub_noAddr : ⊢@{IProp GF}
      (evalTyAppPreds κ0 (.poly optTv0Id [TyApp.ofPoly κ0 u32Id] [] [])).ownNoAddr γt (.variant 1 [.int 42]) := by
    rw [evalTyAppPreds_ownNoAddr]
    unfold evalOwnNoAddr evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true]
    rw [hof_u32, hres_sub_app, hrl_sub, show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl, hgp_opt7]
    dsimp only
    rw [hadt_opt, hrc_sub_loc]
    simp only [hsem_opt, optAdtDecl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hty]
    simp only [hvget, List.find?]
    rw [show ((0 : Int) == 1) = false from rfl, show ((1 : Int) == 1) = true from rfl]
    dsimp only
    simp only [mkAdtSubApps, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, hbt_nil]
    dsimp only [tv0Id]
    isplitr; · ipureintro; rfl
    unfold evalOwnNoAddrList
    isplitr
    · unfold evalOwnNoAddr evalOwnNoAddrPoly
      simp only [TyApp.polyWith_true]
      rw [hres_inner_b _, hrl_inner_b _, show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl, hgp_0]
      dsimp only [bind, Except.bind]
      simp only [beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero]
      rw [evalOwnNoAddr_polyWith]
      unfold evalOwnNoAddrPoly
      rw [hres_inner1_b _, hrl_sub, show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl, hgp_0]
      dsimp only [bind, Except.bind]
      simp only [beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero]
      unfold evalOwnNoAddr evalOwnNoAddrPoly
      simp only [TyApp.polyWith_true]
      rw [hres_u32_app, show TyApp.resolveList? X86_64 pc κ0 ([] : List TyApp) true 64 = .ok [] from rfl,
        show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl, hgp_u32]
      iexists 42; ipureintro; exact ⟨rfl, h42⟩
    · unfold evalOwnNoAddrList; exact @BIBase.Entails.rfl (IProp GF) _ _
  obtain ⟨hvv_opt, _, _⟩ := main_val_optU32_facts hpoly hadts κ0 γt hres_opt harg_nil hc_nil htr_nil
  have h_sub_conc : ⊢@{IProp GF}
      concretizesApp κ0 (.poly optTv0Id [TyApp.ofPoly κ0 u32Id] [] []) (.variant 1 [.int 42]) (.Variant 1 (.Tuple [.Int 42])) 64 := by
    unfold concretizesApp concretizesPolyApp
    simp only [TyApp.polyWith_true]
    rw [hof_u32, hres_sub_app, hrl_sub, show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl, hgp_opt7]
    dsimp only
    rw [hadt_opt, hrc_sub]
    simp only [hsem_opt, optAdtDecl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hty]
    simp only [hvget, beq_self_eq_true, ↓reduceIte, List.find?]
    rw [show ((0 : Int) == 1) = false from rfl]
    dsimp only
    simp only [mkAdtSubApps, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, hbt_nil]
    dsimp only [tv0Id]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · unfold concretizesList
      isplitr
      · unfold concretizesApp concretizesPolyApp
        simp only [TyApp.polyWith_true]
        rw [hres_inner_b _, hrl_inner_b _, show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl, hgp_0]
        dsimp only [bind, Except.bind]
        simp only [beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero]
        rw [concretizesApp_polyWith]
        unfold concretizesPolyApp
        rw [hres_inner1_b _, hrl_sub, show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl, hgp_0]
        dsimp only [bind, Except.bind]
        simp only [beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero]
        unfold concretizesApp concretizesPolyApp
        simp only [TyApp.polyWith_true]
        rw [hres_u32_app, show TyApp.resolveList? X86_64 pc κ0 ([] : List TyApp) true 64 = .ok [] from rfl,
          show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl, hgp_u32]
        iexists 42
        ipureintro; exact ⟨rfl, rfl, h42⟩
      · unfold concretizesList; exact @BIBase.Entails.rfl (IProp GF) _ _
    · rw [← hty]; exact hvv_opt
  have huc42 : (LLBCVal.variant 1 [LLBCVal.int 42]).hasNoOuterUnsafeCell = true := by
    simp [LLBCVal.hasNoOuterUnsafeCell]
  have hopt_sized : r_opt.pointee.layout.isSized = true := by rw [hopt_pt]; rfl
  have hadt42 : r_opt.pointee.freeze = true ∨ (LLBCVal.variant 1 [LLBCVal.int 42]).hasNoOuterAdt = true :=
    Or.inr (by simp [LLBCVal.hasNoOuterAdt])
  iintro Hplace0
  icases (ownValPlace_iff_ownVal hFuel SemCtxOwnValWf.empty κ0 hres_opt hopt_sized γt p
      (.variant 1 [.int 42]) rfl rfl huc42 hadt42).mp $$ Hplace0 with
    ⟨%mv, Hpts, #Hconc, _⟩
  have hmv_eq : concretizesPoly κ0 optU32Id (.variant 1 [.int 42]) mv ⊢@{IProp GF}
      ⌜mv = .Variant 1 (.Tuple [.Int 42])⌝ := by
    iintro Hc'
    have hgp_opt9 : getPolyTy? pc.bundle optU32Id = .ok (.Adt optDeclId [3] [] []) := by
      rw [getPolyTy?_eq_of_eq hpoly]; rfl
    have hres_opt9 : TyApp.resolve? X86_64 pc κ0 (TyApp.ofPoly κ0 optU32Id) false 64 = .ok r_opt :=
      (TyApp.resolve?_ofPoly pc κ0 optU32Id false 64).trans hres_opt
    have hrl0 : TyApp.resolveList? X86_64 pc κ0 ((List.range κ0.tyArgs.length).map .base) true 64 = .ok [] := by
      simp [harg_nil, TyApp.resolveList?]; rfl
    have htrs0 : TyApp.resolveTraitArgs? X86_64 pc κ0 ((List.range κ0.traitArgs.length).map .clause) = .ok [] := by
      simp [htr_nil, TyApp.resolveTraitArgs?]; rfl
    irevert Hc'
    unfold concretizesPoly concretizesApp concretizesPolyApp
    simp only [TyApp.polyWith_true]
    dsimp only [TyApp.ofPoly] at hres_opt9 ⊢
    rw [hres_opt9, hrl0, htrs0, hgp_opt9]
    rw [harg_nil, hc_nil, htr_nil]
    dsimp only [List.range_zero, List.map_nil]
    rw [hadt_opt, hrc_nil]
    simp only [hsem_opt, optAdtDecl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hty]
    cases mv with
    | Variant d' data =>
      cases data with
      | Tuple mvs =>
        dsimp only
        cases hd' : ((1 : Int) == d')
        · simp only [Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
        · have heq_d : (1 : Int) = d' := beq_iff_eq.mp hd'
          subst heq_d
          simp only [↓reduceIte, hvget, List.find?]
          rw [show ((0 : Int) == 1) = false from rfl, show ((1 : Int) == 1) = true from rfl]
          dsimp only
          simp only [mkAdtSubApps, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
            List.length_nil, List.range_zero, hbt_nil0]
          iintro ⟨⟨_, %hlen⟩, Hlist, _⟩
          rcases mvs with _ | ⟨mv0, _ | _⟩
          · simp at hlen
          · irevert Hlist
            unfold concretizesList
            iintro ⟨Hc0, _⟩
            irevert Hc0
            unfold concretizesApp concretizesPolyApp
            simp only [TyApp.polyWith_true]
            dsimp only [u32Id, tv0Id] at hres_tv0_app_b hrl_sub_b ⊢
            rw [hres_tv0_app_b _, hrl_sub_b _, show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl, hgp_0]
            dsimp only [bind, Except.bind]
            simp only [beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero]
            rw [concretizesApp_polyWith]
            unfold concretizesPolyApp
            dsimp only [u32Id] at hres_u32_app_b ⊢
            have hgp_3_nat : getPolyTy? pc.bundle 3 = .ok (.Int scU32Int) := hgp_u32
            rw [hres_u32_app_b _, show TyApp.resolveList? X86_64 pc κ0 ([] : List TyApp) true 64 = .ok [] from rfl,
              show TyApp.resolveTraitArgs? X86_64 pc κ0 [] = .ok [] from rfl, hgp_3_nat]
            iintro ⟨%n, %hn1, %hmv0, _⟩
            injection hn1 with hn2
            subst hn2
            ipureintro
            rw [hmv0]
          · simp at hlen
      | Bool _ | Int _ | Ptr _ | Variant _ _ | Union _ => iintro %hf; cases hf
    | Bool _ | Int _ | Ptr _ | Tuple _ | Union _ => iintro %hf; cases hf
  icases hmv_eq $$ Hconc with %hmv
  subst hmv
  have htr_sub : TyApp.TraitRefsWf X86_64 pc.env.prog (.poly optTv0Id [TyApp.ofPoly κ0 u32Id] [] []) := by
    rw [hof_u32]
    simp [TyApp.TraitRefsWf, TyApp.TraitRefsWf.TraitRefsWfList, TyApp.TraitRefsWf.TraitRefsWfTraitArgs]
  have hnc_sub : TyAppNoCycleStubs (.poly optTv0Id [TyApp.ofPoly κ0 u32Id] [] []) := by
    rw [hof_u32]
    exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩
  have hres_sub_app' : TyApp.resolve? X86_64 pc κ0 (.poly optTv0Id [TyApp.ofPoly κ0 u32Id] [] []) false 64 = .ok r_opt := by
    rw [hof_u32]; exact hres_sub_app
  ihave Hplace_sub := (evalTyAppPreds_ownPlace_iff_ownVal hFuel SemCtxOwnValWf.empty κ0 htr_sub hnc_sub
    hres_sub_app' hopt_sized γt p (.variant 1 [.int 42]) rfl rfl huc42 hadt42).mpr $$ [Hpts]
  · iexists (.Variant 1 (.Tuple [.Int 42]))
    isplitl [Hpts]; · iexact Hpts
    isplitr
    · ihave Hsc := h_sub_conc; iexact Hsc
    · ihave Hsn := h_sub_noAddr; iexact Hsn
  have h_ent : (evalTyAppPreds κ0 (.poly optTv0Id [TyApp.ofPoly κ0 u32Id] [] [])).ownPlace γt p (.variant 1 [.int 42]) ⊢@{IProp GF}
      ownValPlace κ_opt γt p optTv0Id (.variant 1 [.int 42]) := h_tr.mpr
  iapply h_ent
  iexact Hplace_sub

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem main_inbounds_of_alloc_end {ba : Address} {sz : Size}
    (hpos : 0 < ba) (hend : SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true) :
    SpecInt.inBounds ba .Unsigned (Target.ptrSize X86_64) = true ∧ ba ≠ 0 := by
  exact ⟨specInt_inBounds_unsigned_le (Int.le_of_lt hpos)
    (Int.le_add_of_nonneg_right (Int.natCast_nonneg sz.raw)) hend, Int.ne_of_gt hpos⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem main_pair_wf_and_inhabited
    {pc : ProgCtx X86_64} (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (κ0 : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF)))
    {r_pair : ResolvedTy} (hres : κ0.resolvePoly? pairId false 64 = .ok r_pair) :
    ∃ sz al,
      r_pair.ty.Wf X86_64 pc.env.prog ∧
      r_pair.ty.layout? X86_64 = some (.Sized sz al) ∧
      r_pair.pointee.layout = .Sized sz al ∧
      r_pair.pointee.inhabited = true ∧
      SpecInt.inBounds sz.bytes .Signed (Target.ptrSize X86_64) = true := by
  have hgp_pair : getPolyTy? pc.bundle pairId = .ok (.Adt pairDeclId [] [] []) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hadt_pair : findAdt? pc.bundle pairDeclId = .ok pairAdtDecl := by
    rw [findAdt?_eq_of_eq hadts]; rfl
  have hgp_u32 : getPolyTy? pc.bundle u32Id = .ok (.Int scU32Int) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  obtain ⟨rTys, mConsts, rTraits, rFields, sizedFields, head, unsized, _, hmap, hpt_str, htyWf,
      hlay, hpwf, _, _, _, hinh, _⟩ :=
    resolvePoly?_struct_inv pc.oracleValid pc.polyTysWf κ0.monoEnvWf hgp_pair hadt_pair
      rfl rfl (pc.oracleExact pairDeclId) hres
  have hlen_f : rFields.length = 2 := by
    have h0 := hmap
    simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, Pure.pure, Except.pure] at h0
    cases hru : MiniRust.Poly.resolvePoly? X86_64 pc.bundle.withFreshClosures
        { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } u32Id with
    | error _ => rw [hru] at h0; simp at h0
    | ok r0 =>
      rw [hru] at h0
      simp only [Except.ok.injEq] at h0
      rw [← h0]; rfl
  have hf_inh : ∀ f ∈ rFields, f.pointee.inhabited = true := by
    intro f hf
    have h0 := hmap
    simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, Pure.pure, Except.pure] at h0
    have hres_f : MiniRust.Poly.resolvePoly? X86_64 pc.bundle.withFreshClosures
        { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
        u32Id false 64 = .ok f := by
      cases hru : MiniRust.Poly.resolvePoly? X86_64 pc.bundle.withFreshClosures
          { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } u32Id with
      | error _ => rw [hru] at h0; simp at h0
      | ok r0 =>
        rw [hru] at h0
        simp only [Except.ok.injEq] at h0
        rw [← h0] at hf
        rcases List.mem_cons.mp hf with rfl | hf'
        · rfl
        · rw [List.mem_singleton.mp hf']
    have hr_const : ∀ env', ∃ ru,
        MiniRust.Poly.resolvePoly? X86_64 pc.bundle.withFreshClosures env' u32Id false 64 = .ok ru ∧
        ru.pointee.inhabited = true := by
      intro env'
      unfold MiniRust.Poly.resolvePoly?
      rw [show getPolyTy? pc.bundle.withFreshClosures u32Id = .ok (.Int scU32Int) from hgp_u32]
      exact ⟨_, rfl, rfl⟩
    obtain ⟨ru, hru_c, hru_inh⟩ := hr_const _
    rw [hru_c] at hres_f
    cases hres_f
    exact hru_inh
  have hinh_true : r_pair.pointee.inhabited = true := by
    rw [hinh, List.all_eq_true]
    exact fun f hf => hf_inh f hf
  cases hpl : r_pair.pointee.layout with
  | Sized sz al =>
    rw [hpl] at hlay
    have hvs := ty_wf_layout_sized_validSize X86_64 pc.env.prog r_pair.ty sz al htyWf hlay
    have hinb : SpecInt.inBounds sz.bytes .Signed (Target.ptrSize X86_64) = true :=
      hvs
    exact ⟨sz, al, htyWf, hlay, rfl, hinh_true, hinb⟩
  | Slice _ _ | TraitObject _ | Tuple _ _ =>
    obtain ⟨sizedFields', head', hpt, _⟩ := resolvePoly?_pair_inv hpoly hadts κ0 hres
    have hnot_unsized : r_pair.ty.layout? X86_64 = some r_pair.pointee.layout := hlay
    rw [hpt, hpl] at hnot_unsized
    unfold Ty.layout? at hnot_unsized
    cases head'
    cases hnot_unsized

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem main_optU32_wf_and_inhabited
    {pc : ProgCtx X86_64} (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (κ0 : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF)))
    {r_opt : ResolvedTy} (hres : κ0.resolvePoly? optU32Id false 64 = .ok r_opt) :
    ∃ sz al,
      r_opt.ty.Wf X86_64 pc.env.prog ∧
      r_opt.ty.layout? X86_64 = some (.Sized sz al) ∧
      r_opt.pointee.layout = .Sized sz al ∧
      r_opt.pointee.inhabited = true ∧
      SpecInt.inBounds sz.bytes .Signed (Target.ptrSize X86_64) = true := by
  have hgp_opt : getPolyTy? pc.bundle optU32Id = .ok (.Adt optDeclId [3] [] []) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hadt_opt : findAdt? pc.bundle optDeclId = .ok optAdtDecl := by
    rw [findAdt?_eq_of_eq hadts]; rfl
  obtain ⟨rTys', mConsts', rTraits', rVariants, _, _, _, size, align, _, hmvars, _, htyWf, hlay, hpl, _, _, _, hinh, _⟩ :=
    resolvePoly?_enum_inv pc.oracleValid pc.polyTysWf κ0.monoEnvWf hgp_opt hadt_opt
      rfl rfl (pc.oracleExact optDeclId) hres
  have hinh_true : r_opt.pointee.inhabited = true := by
    rw [hinh, List.any_eq_true]
    simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, Pure.pure, Except.pure] at hmvars
    cases hrv : MiniRust.Poly.resolvePoly? X86_64 pc.bundle.withFreshClosures
        { tyArgs := rTys', constArgs := mConsts', traitArgs := rTraits' } tv0Id with
    | error _ => rw [hrv] at hmvars; simp at hmvars
    | ok rv =>
      rw [hrv] at hmvars
      simp only [Except.ok.injEq] at hmvars
      rw [← hmvars]
      exact ⟨(0, []), List.Mem.head _, by simp⟩
  have hlay_eq : r_opt.ty.layout? X86_64 = some (.Sized size align) := by rw [hpl] at hlay; exact hlay
  have hvs := ty_wf_layout_sized_validSize X86_64 pc.env.prog r_opt.ty size align htyWf hlay_eq
  have hinb : SpecInt.inBounds size.bytes .Signed (Target.ptrSize X86_64) = true :=
    hvs
  exact ⟨size, align, htyWf, hlay_eq, hpl, hinh_true, hinb⟩

/-- Uniform `LValWP` rule for `.AddrOf (.Local ⟨mkName x⟩) (.Ref .Mutable pointee)` on a stack local
    currently owned in `LLBCFrame` (`locOwn γf (.alloc id) pty v_x`). Works identically for
    ZSTs (`()`), structs (`Pair`), and enums (`MyOption<u32>`) without external `alloc_alive`. -/
private theorem main_lval_addrOf_local_mut
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hFuel : BundleFuelStable X86_64 pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ0 : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64))
    (x : Nat) (id : AllocId) (ba : Address) (pty : PolyTyId) (v_x : LLBCVal)
    {rty : ResolvedTy} {sz : Size} {al : Align}
    (hcur : self.curFrame = .ret fr)
    (hres : κ0.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? X86_64 = some (.Sized sz al))
    (hpt : rty.pointee.layout = .Sized sz al)
    (hinh : rty.pointee.inhabited = true)
    (hba_pos : 0 < ba) (hend_inb : SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (hal_ok : al.isAligned ba = true)
    (hsz_inb : SpecInt.inBounds sz.bytes .Signed (Target.ptrSize X86_64) = true)
    (hno : v_x.hasOuterLoan = false) (hbot : v_x.hasNoBot = true) (huc : v_x.hasNoOuterUnsafeCell = true)
    (hadt : rty.pointee.freeze = true ∨ v_x.hasNoOuterAdt = true) :
    localPlace X86_64 fr x id ba rty.ty sz al ∗
      locOwn (GF := GF) γf (.alloc id) pty v_x ⊢@{IProp GF}
      LValWP κ0 γt γf SpawnOblig TermPost tid ⊤ F F self
        (.AddrOf (.Local ⟨mkName x⟩) (.Ref .Mutable rty.pointee))
        (fun mv mty => iprop(∃ ℓ : Loan,
          ⌜mv = .Ptr (stackPlace id ba).ptr ∧ mty = .Ptr (.Ref .Mutable rty.pointee)⌝ ∗
          (ℓ ↦addr stackPlace id ba) ∗
          locOwn (GF := GF) γf (.alloc id) pty (.loanMut ℓ) ∗
          (ℓ ↦mut[κ0, γt, pty] v_x) ∗
          live_place_inbounds X86_64 (stackPlace id ba) sz)) := by
  have ⟨hba_inb, hnz⟩ := main_inbounds_of_alloc_end hba_pos hend_inb
  have ⟨init, hstk⟩ : ∃ init, self.stack = init ++ [fr] := by
    have h : ∀ xs : List (StackFrame (BasicMem X86_64)),
        (SpecList.last xs).unwrapM "Thread.curFrame called on empty stack" = .ret fr →
        ∃ init, xs = init ++ [fr] := by
      intro xs hxs
      induction xs with
      | nil => simp [SpecList.last, Option.unwrapM, specPanic] at hxs
      | cons a t ih =>
        cases t with
        | nil =>
          simp [SpecList.last, Option.unwrapM, Pure.pure] at hxs
          injection hxs with hxs
          subst hxs; exact ⟨[], rfl⟩
        | cons _ _ =>
          obtain ⟨init', hinit'⟩ := ih hxs
          exact ⟨a :: init', by rw [hinit']; rfl⟩
    exact h self.stack hcur
  have hmeta : rty.pointee.layout.metaKind = .None := by rw [hpt]; rfl
  have hcomp_sz : pc.env.computeSize rty.pointee.layout none = .ret sz := by
    rw [hpt]; rfl
  have hcomp_al : pc.env.computeAlign rty.pointee.layout none = .ret al := by
    rw [hpt]; rfl
  have hres_app : TyApp.resolve? X86_64 pc κ0 (TyApp.ofPoly κ0 pty) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ0 pty false 64).trans hres
  have hptr_valid : ⊢@{IProp GF} ptr_valid X86_64 pc.env (stackPlace id ba).ptr (.Ref .Mutable rty.pointee) := by
    unfold ptr_valid
    dsimp only [stackPlace, PtrType.metaKind, PtrType.safePointee]
    rw [hmeta]
    isplitr; · ipureintro; exact hba_inb
    isplitr; · ipureintro; trivial
    iexists sz, al
    ipureintro
    exact ⟨hcomp_sz, hcomp_al, hsz_inb, hnz, hal_ok, hinh⟩
  let D : IProp GF := iprop(LLBCFrame κ0 γt γf ∗ NaPool γt F ∗
    localPlace X86_64 fr x id ba rty.ty sz al ∗ locOwn (GF := GF) γf (.alloc id) pty v_x)
  have hDeref : D ⊢@{IProp GF}
      WPi embedLangStep tid (ExceptT.run (pc.env.checkPtrDerefLang (stackPlace id ba).ptr (.Ref .Mutable rty.pointee))) @>
        langH X86_64 SpawnOblig NoErrPost; ⊤ {{ _x, D }} := by
    iintro ⟨Hframe, Hpool, #Hloc, Hfrag⟩
    iunfold LLBCFrame at Hframe
    iunfold locOwn at Hfrag
    icases Hframe with ⟨%Ω, Hauth, Hcells⟩
    icases frameMap_lookup $$ Hauth Hfrag with %hget
    icases (ownFrameCells_delete κ0 γt hget).mp $$ Hcells with ⟨Hcell, Hrest⟩
    unfold locCells
    icases Hcell with ⟨%ba', %sz', %al', %rty', ⟨%hres', %hlay'⟩, Htok, Hplace⟩
    rw [hres] at hres'; cases hres'
    rw [hlay] at hlay'; cases hlay'
    icases localPlace_agree_stackSlotTok $$ Hloc Htok with ⟨Htok, ⟨%hba', _, _⟩⟩
    icases (by rw [hba'] : stackSlotTok X86_64 id .Stack ba' sz al ⊢
      stackSlotTok X86_64 id .Stack ba sz al) $$ Htok with Htok
    icases stackSlotTok_to_live_place_inbounds id .Stack ba sz al $$ Htok with ⟨Htok, #Hinb0⟩
    icases (by rw [hba'] : ownValPlace κ0 γt (stackPlace id ba') pty v_x ⊢
      ownValPlace κ0 γt (stackPlace id ba) pty v_x) $$ Hplace with Hplace
    have hsized : rty.pointee.layout.isSized = true := by rw [hpt]; rfl
    icases (ownValPlace_iff_ownVal hFuel hSemWf κ0 hres hsized γt (stackPlace id ba) v_x hno hbot huc hadt).mp $$ Hplace with
      ⟨%mv, Hpts, #Hconc, Hno⟩
    ihave Hchk := iwp_checkPtrDerefLang_live SpawnOblig NoErrPost tid (Ms := ⊤) pc.env
      (stackPlace id ba) (.own 1) mv rty.ty (.Ref .Mutable rty.pointee) rty.pointee sz al
      rfl hcomp_sz hlay $$ [Hpts]
    · isplitl [Hpts]; · iexact Hpts
      dsimp only [stackPlace]; iexact Hinb0
    iapply wpi_wand $$ Hchk
    iintro %_ Hpts'
    ihave Hplace' := (ownValPlace_iff_ownVal hFuel hSemWf κ0 hres hsized γt (stackPlace id ba) v_x hno hbot huc hadt).mpr $$
      [Hpts' Hconc Hno]
    · iexists mv; iframe Hpts' Hconc Hno
    ihave Hcell' : locCells κ0 γt (.alloc id) ⟨pty, v_x⟩ $$ [Htok Hplace']
    · unfold locCells
      iexists ba, sz, al, rty
      isplitr; · ipureintro; exact ⟨hres, hlay⟩
      iframe Htok Hplace'
    ihave Hcells' := (ownFrameCells_delete κ0 γt hget).mpr $$ [Hcell' Hrest]
    · iframe Hcell' Hrest
    unfold D
    isplitl [Hauth Hcells']
    · unfold LLBCFrame; iexists Ω; iframe Hauth Hcells'
    · isplitl [Hpool]; · iexact Hpool
      isplitr; · iexact Hloc
      unfold locOwn; iexact Hfrag
  let Φ_val : (Value (BasicProvenance Unit) × MiniRust.Ty) × Thread (BasicMem X86_64) → IProp GF :=
    fun ((mv, mty), th1) => iprop(⌜th1 = self⌝ ∗ LLBCFrame κ0 γt γf ∗ NaPool γt F ∗
      ⌜mv = .Ptr (stackPlace id ba).ptr ∧ mty = .Ptr (.Ref .Mutable rty.pointee)⌝ ∗
      localPlace X86_64 fr x id ba rty.ty sz al ∗
      locOwn (GF := GF) γf (.alloc id) pty v_x)
  let P_val : IProp GF := iprop(LLBCFrame κ0 γt γf ∗ NaPool γt F ∗
    localPlace X86_64 fr x id ba rty.ty sz al ∗ locOwn (GF := GF) γf (.alloc id) pty v_x)
  have hplace : P_val ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalPlaceLang pc.env (.Local ⟨mkName x⟩)).run) @>
        langH X86_64 SpawnOblig NoErrPost; ⊤
        {{ fun ((p, _), th1) => iprop(∃ init' frame D',
          ⌜th1.stack = init' ++ [frame] ∧
            (D' ⊢ WPi (embedLangStep tid (pc.env.checkPtrDerefLang p.ptr (.Ref .Mutable rty.pointee)).run) @>
              langH X86_64 SpawnOblig NoErrPost; ⊤ {{ fun _ => D' }})⌝ ∗
          ptr_valid X86_64 pc.env p.ptr (.Ref .Mutable rty.pointee) ∗ D' ∗
          (ptr_valid X86_64 pc.env p.ptr (.Ref .Mutable rty.pointee) ∗ D' -∗
            Φ_val ((.Ptr p.ptr, .Ptr (.Ref .Mutable rty.pointee)), th1))) }} := by
    iintro ⟨Hframe, Hpool, #Hloc, Hfrag⟩
    ihave Hpl := lplace_local (E := ⊤) κ0 γt γf SpawnOblig NoErrPost tid self fr x id ba rty.ty sz al hcur $$ Hloc
    iunfold LPlaceWP at Hpl
    ihave Hpl' := Hpl $$ Hframe Hpool
    iapply wpi_wand $$ Hpl'
    iintro %res ⟨%hth1, Hframe', Hpool', %hp_eq, %hmty_eq⟩
    rcases res with ⟨⟨p, mty⟩, th1⟩
    dsimp only at hth1 hp_eq hmty_eq
    subst hth1 hp_eq hmty_eq
    iexists init, fr, D
    isplitr
    · ipureintro; exact ⟨hstk, hDeref⟩
    ihave #Hpv := hptr_valid
    isplitr; · iexact Hpv
    isplitl [Hframe' Hpool' Hfrag]
    · unfold D; iframe Hframe' Hpool' Hloc Hfrag
    · iintro ⟨_, Hframe'', Hpool'', #Hloc', Hfrag'⟩
      dsimp only [Φ_val]
      isplitr; · ipureintro; rfl
      isplitl [Hframe'']; · iexact Hframe''
      isplitl [Hpool'']; · iexact Hpool''
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      iframe Hloc' Hfrag'
  have hval_base :
      localPlace X86_64 fr x id ba rty.ty sz al ∗
        locOwn (GF := GF) γf (.alloc id) pty v_x ⊢@{IProp GF}
      LValWP κ0 γt γf SpawnOblig TermPost tid ⊤ F F self
        (.AddrOf (.Local ⟨mkName x⟩) (.Ref .Mutable rty.pointee))
        (fun mv mty => iprop(⌜mv = .Ptr (stackPlace id ba).ptr ∧ mty = .Ptr (.Ref .Mutable rty.pointee)⌝ ∗
          localPlace X86_64 fr x id ba rty.ty sz al ∗
          locOwn (GF := GF) γf (.alloc id) pty v_x)) := by
    unfold LValWP
    iintro ⟨#Hloc, Hfrag⟩ Hframe Hpool
    ihave Haddr_wp := iwp_evalValue_addrOf SpawnOblig TermPost tid self pc.env
      (.Local ⟨mkName x⟩) (.Ref .Mutable rty.pointee) Φ_val P_val hplace $$ [Hframe Hpool Hfrag]
    · unfold P_val; iframe Hframe Hpool Hloc Hfrag
    iexact Haddr_wp
  iintro ⟨#Hloc0, Hfrag0⟩
  ihave Hvb := hval_base $$ [Hfrag0]
  · isplitr; · iexact Hloc0
    iexact Hfrag0
  iapply (LValWP_lupd_r κ0 γt γf SpawnOblig TermPost tid
    (Φ := fun mv mty => iprop(⌜mv = .Ptr (stackPlace id ba).ptr ∧ mty = .Ptr (.Ref .Mutable rty.pointee)⌝ ∗
      localPlace X86_64 fr x id ba rty.ty sz al ∗ locOwn (GF := GF) γf (.alloc id) pty v_x))) $$ [Hvb]
  · iexact Hvb
  iintro %mv %mty ⟨⟨%hmv, %hmty⟩, #Hloc, Hfrag⟩
  subst hmv hmty
  unfold LUpd
  iintro Hframe Hpool
  imod loanAddrTok_alloc (stackPlace id ba) with ⟨%ℓ, #Haddr⟩
  have hacc := lupd_loc_stack_acc κ0 γt γf (E₁ := ⊤) (E₂ := ⊤) (F₁ := F) (F₂ := F) id pty v_x
    (Q := fun v' => iprop(⌜v' = .loanMut ℓ⌝ ∗ (ℓ ↦mut[κ0, γt, pty] v_x) ∗
      live_place_inbounds X86_64 (stackPlace id ba) sz))
  unfold LUpd at hacc
  ihave Hacc1 := hacc $$ Hfrag
  ihave Hacc2 := Hacc1 $$ []
  · iintro %ba' %sz' %al' %rty' ⟨%hres', %hlay'⟩ Htok Hplace Hpool_in
    rw [hres] at hres'; cases hres'
    rw [hlay] at hlay'; cases hlay'
    icases localPlace_agree_stackSlotTok $$ Hloc Htok with ⟨Htok, ⟨%hba', _, _⟩⟩
    icases stackSlotTok_to_live_place_inbounds id .Stack ba' sz al $$ Htok with ⟨Htok, #Hinb0_raw⟩
    ihave #Hinb0 := (by dsimp only [stackPlace]; rw [hba'] :
      live_place_inbounds X86_64 { ptr := ({ addr := ba', provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } sz ⊢
      live_place_inbounds X86_64 (stackPlace id ba) sz) $$ Hinb0_raw
    icases (by rw [hba'] : ownValPlace κ0 γt (stackPlace id ba') pty v_x ⊢
      ownValPlace κ0 γt (stackPlace id ba) pty v_x) $$ Hplace with Hplace
    ihave Hmut := loanMutTok_of_place κ0 γt $$ Haddr Hplace
    ihave Hloan := (evalTyAppPreds_ownPlace_loanMut κ0 hres_app γt (stackPlace id ba) ℓ).mpr $$ Haddr
    ihave Hloan' := (by unfold ownValPlace; rw [← hba'] :
      (evalTyAppPreds κ0 (TyApp.ofPoly κ0 pty)).ownPlace γt (stackPlace id ba) (.loanMut ℓ) ⊢
      ownValPlace κ0 γt (stackPlace id ba') pty (.loanMut ℓ)) $$ Hloan
    iexists (.loanMut ℓ)
    iframe Htok Hloan' Hpool_in Hmut Hinb0
    ipureintro; rfl
  imod Hacc2 $$ Hframe Hpool with ⟨Hframe', Hpool', %v', Hfrag', ⟨%hv', Hmut, #Hinb'⟩⟩
  subst hv'
  imodintro
  iframe Hframe' Hpool'
  iexists ℓ
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iframe Haddr Hfrag' Hmut Hinb'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Unpack a borrowed stack slot (`locOwn γf (.alloc id) pty (.loanMut ℓ)` + `(ℓ ↦mut[κ_callee, γt, pty_callee] v')`)
    into `stackSlotTok` + `live_place_pts` inside `LUpd1`, ready for `swap_lstmt_storageDead_live`. -/
private theorem main_lupd_unpack_loanMut
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hSemWf : SemCtxOwnValWf sem)
    (κ0 κ_callee : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {F : CoPset} (id : AllocId) (ba : Address) (pty pty_callee : PolyTyId) (ℓ : Loan) (v' : LLBCVal)
    {rty : ResolvedTy} {sz : Size} {al : Align}
    (hres : κ0.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? X86_64 = some (.Sized sz al))
    (hres_cal : ∃ rc, κ_callee.resolvePoly? pty_callee false 64 = .ok rc ∧ rc.ty = rty.ty ∧
      rc.pointee.layout.isSized = true ∧ (rc.pointee.freeze = true ∨ v'.hasNoOuterAdt = true))
    (hno : v'.hasOuterLoan = false) (hbot : v'.hasNoBot = true) (huc : v'.hasNoOuterUnsafeCell = true) :
    alloc_info (T := X86_64) id .Stack ba sz al ∗
    locOwn (GF := GF) γf (.alloc id) pty (.loanMut ℓ) ∗
      (ℓ ↦mut[κ_callee, γt, pty_callee] v') ⊢@{IProp GF}
      LUpd1 κ0 γt γf ⊤ F
        (iprop(stackSlotTok X86_64 id .Stack ba sz al ∗
          ∃ mv : MrValue, live_place_pts X86_64 pc.env (stackPlace id ba) (.own 1) mv rty.ty)) := by
  iintro ⟨#Hinfo, Hfrag, Hmut⟩
  obtain ⟨rc, hrc, hrc_ty, hrc_sized, hrc_adt⟩ := hres_cal
  ihave Hfree := main_free_stack_loanMut κ0 γt γf id pty ℓ $$ Hfrag
  iapply (LUpd_mono κ0 γt γf) $$ [Hmut] Hfree
  iintro ⟨%ba', %sz', %al', %rty', ⟨%hres', %hlay'⟩, Htok, #Haddr⟩
  rw [hres] at hres'; cases hres'
  rw [hlay] at hlay'; cases hlay'
  icases stackSlotTok_extract_info id .Stack ba' sz al $$ Htok with ⟨Htok, #Hinfo'⟩
  icases alloc_info_agree (T := X86_64) id .Stack .Stack ba' ba sz sz al al $$ Hinfo' Hinfo with
    ⟨_, %hba_eq, _, _⟩
  icases (by rw [hba_eq] : stackSlotTok X86_64 id .Stack ba' sz al ⊢
    stackSlotTok X86_64 id .Stack ba sz al) $$ Htok with Htok'
  icases (by rw [hba_eq] : (ℓ ↦addr stackPlace id ba') ⊢ (ℓ ↦addr stackPlace id ba)) $$ Haddr with #Haddr'
  isplitl [Htok']; · iexact Htok'
  icases main_loanMutTok_unpack_live hFuel hSemWf κ_callee γt (stackPlace id ba) ℓ pty_callee v'
    hrc hrc_sized hno hbot huc hrc_adt $$ Haddr' Hmut with ⟨%mv, Hpts⟩
  rw [hrc_ty]
  iexists mv; iexact Hpts

private theorem polyStmtsWP_cons_unfold
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ0 : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (th : Thread (BasicMem X86_64))
    (head : PolyStatement) (pRest : List PolyStatement)
    (mStmt : MiniRust.Statement) (mRest : List MiniRust.Statement)
    (TermCont : Thread (BasicMem X86_64) → IProp GF) :
    PolyStmtsWP κ0 γt γf TermPost tid F th (head :: pRest) (mStmt :: mRest) TermCont =
      iprop(▷ LStmtWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th mStmt fun th1 =>
        iprop(∃ callers1 fr1 callers0 fr0,
          ⌜th.stack = callers0 ++ [fr0] ∧ th1.stack = callers1 ++ [fr1] ∧ th1.state = .Enabled ∧
            fr1.func = fr0.func ∧ fr1.next_block = fr0.next_block ∧ fr1.next_stmt = fr0.next_stmt⌝ ∗
          PolyStmtsWP κ0 γt γf TermPost tid F
            { stack := callers1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }],
              state := th1.state, unwind_payloads := th1.unwind_payloads } pRest mRest TermCont)) := by
  conv => lhs; unfold PolyStmtsWP

/-- Generic `PolyStmtsWP` step for `.StorageLive x` using `lstmt_storageLive_fresh`. -/
private theorem main_polyStmtsWP_storageLive
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} {tbl : MonoTables}
    (κ0 : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (x : Nat) (pty : PolyTyId) {rty : ResolvedTy} {sz : Size} {al : Align}
    {pRest : List PolyStatement} {mStmt : MiniRust.Statement} {mRest : List MiniRust.Statement}
    (hst : StmtInst X86_64 pc.bundle pc.env.prog tbl κ0.monoEnv (.StorageLive x) mStmt)
    (hres : κ0.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? X86_64 = some (.Sized sz al))
    (hwf : rty.ty.Wf X86_64 pc.env.prog)
    (hfty : fr.func.locals.get ⟨mkName x⟩ = some rty.ty)
    (hget : fr.locals.get ⟨mkName x⟩ = none)
    (TermCont : Thread (BasicMem X86_64) → IProp GF) :
    (∀ (id : AllocId) (ba : Address),
      ⌜0 < ba ∧ al.isAligned ba = true ∧
        SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true⌝ -∗
      localPlace X86_64
        { fr with
          locals := fr.locals.insertOnly ⟨mkName x⟩ { addr := ba, provenance := some (id, ()) }
          next_stmt := fr.next_stmt + 1 } x id ba rty.ty sz al -∗
      locOwn (GF := GF) γf (.alloc id) pty .bot -∗
      PolyStmtsWP κ0 γt γf TermPost tid F
        { stack := callers ++ [{ fr with
            locals := fr.locals.insertOnly ⟨mkName x⟩ { addr := ba, provenance := some (id, ()) }
            next_stmt := fr.next_stmt + 1 }],
          state := .Enabled, unwind_payloads := up }
        pRest mRest TermCont) ⊢@{IProp GF}
      PolyStmtsWP κ0 γt γf TermPost tid F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        (.StorageLive x :: pRest) (mStmt :: mRest) TermCont := by
  cases hst with | storageLive =>
  conv => rhs; unfold PolyStmtsWP
  iintro Hcont
  inext
  ihave Hsl := lstmt_storageLive_fresh κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    callers fr x pty rfl hres hlay hwf hfty hget $$ []
  · itrivial
  iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcont] Hsl
  iintro %th1 ⟨%id, %ba, ⟨%hpos, %hal, %hinb, %hth1⟩, #Hloc, Hfrag⟩
  subst hth1
  iexists callers,
    { func := fr.func, locals := fr.locals.insertOnly ⟨mkName x⟩ { addr := ba, provenance := some (id, ()) },
      stack_pop_action := fr.stack_pop_action, next_block := fr.next_block, next_stmt := fr.next_stmt,
      extra := fr.extra },
    callers, fr
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  have hloc_eq : localPlace (GF := GF) X86_64
      { func := fr.func, locals := fr.locals.insertOnly ⟨mkName x⟩ { addr := ba, provenance := some (id, ()) },
        stack_pop_action := fr.stack_pop_action, next_block := fr.next_block, next_stmt := fr.next_stmt + 1,
        extra := fr.extra }
      x id ba rty.ty sz al =
      localPlace (GF := GF) X86_64
      { func := fr.func, locals := fr.locals.insertOnly ⟨mkName x⟩ { addr := ba, provenance := some (id, ()) },
        stack_pop_action := fr.stack_pop_action, next_block := fr.next_block, next_stmt := fr.next_stmt,
        extra := fr.extra }
      x id ba rty.ty sz al := rfl
  rw [← hloc_eq]
  ihave Hc := Hcont $$ %id %ba
  iapply Hc
  · ipureintro; exact ⟨hpos, hal, hinb⟩
  · iexact Hloc
  · iexact Hfrag

/-- Generic `PolyStmtsWP` step for `.StorageLive x` using `swap_lstmt_storageLive_uninit_live`. -/
private theorem main_polyStmtsWP_storageLive_uninit
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} {tbl : MonoTables}
    (κ0 : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (x : Nat) (ty : MiniRust.Ty) {sz : Size} {al : Align}
    {pRest : List PolyStatement} {mStmt : MiniRust.Statement} {mRest : List MiniRust.Statement}
    (hst : StmtInst X86_64 pc.bundle pc.env.prog tbl κ0.monoEnv (.StorageLive x) mStmt)
    (hfty : fr.func.locals.get ⟨mkName x⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hwf : ty.Wf X86_64 pc.env.prog)
    (hget : fr.locals.get ⟨mkName x⟩ = none)
    (TermCont : Thread (BasicMem X86_64) → IProp GF) :
    (∀ (id : AllocId) (ba : Address),
      ⌜0 < ba ∧ al.isAligned ba = true ∧
        SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true⌝ -∗
      stackSlotTok X86_64 id .Stack ba sz al -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id ba) (.own 1) ty -∗
      PolyStmtsWP κ0 γt γf TermPost tid F
        { stack := callers ++ [{ fr with
            locals := fr.locals.insertOnly ⟨mkName x⟩ { addr := ba, provenance := some (id, ()) }
            next_stmt := fr.next_stmt + 1 }],
          state := .Enabled, unwind_payloads := up }
        pRest mRest TermCont) ⊢@{IProp GF}
      PolyStmtsWP κ0 γt γf TermPost tid F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        (.StorageLive x :: pRest) (mStmt :: mRest) TermCont := by
  cases hst with | storageLive =>
  conv => rhs; unfold PolyStmtsWP
  iintro Hcont
  inext
  ihave Hsl := swap_lstmt_storageLive_uninit_live κ0 γt γf TermPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    callers fr x ty sz al hfty hlay hwf rfl hget $$ []
  · itrivial
  iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcont] Hsl
  iintro %th1 ⟨%id, %ba, ⟨%hpos, %hal, %hinb, %hth1⟩, Htok, Hpts⟩
  subst hth1
  iexists callers,
    { func := fr.func, locals := fr.locals.insertOnly ⟨mkName x⟩ { addr := ba, provenance := some (id, ()) },
      stack_pop_action := fr.stack_pop_action, next_block := fr.next_block, next_stmt := fr.next_stmt,
      extra := fr.extra },
    callers, fr
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  ihave Hc := Hcont $$ %id %ba
  ihave Hc1 := Hc $$ []
  · ipureintro; exact ⟨hpos, hal, hinb⟩
  iapply Hc1 $$ Htok
  dsimp only [stackPlace]
  iexact Hpts

/-- Generic `PolyStmtsWP` step for `.StorageDead x` using `swap_lstmt_storageDead_live`. -/
private theorem main_polyStmtsWP_storageDead_live
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} {tbl : MonoTables}
    (κ0 : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (x : Nat) (ty : MiniRust.Ty) {sz : Size} {al : Align}
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (id : AllocId) (v : MrValue)
    {pRest : List PolyStatement} {mStmt : MiniRust.Statement} {mRest : List MiniRust.Statement}
    (hst : StmtInst X86_64 pc.bundle pc.env.prog tbl κ0.monoEnv (.StorageDead x) mStmt)
    (hfty : fr.func.locals.get ⟨mkName x⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hrem : fr.locals.remove ⟨mkName x⟩ = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ()))
    (TermCont : Thread (BasicMem X86_64) → IProp GF) :
    stackSlotTok X86_64 id .Stack ptr.addr sz al -∗
    live_place_pts X86_64 pc.env { ptr := ptr.widen none, aligned := true } (.own 1) v ty -∗
    PolyStmtsWP κ0 γt γf TermPost tid F
      { stack := callers ++ [{ fr with locals := locals', next_stmt := fr.next_stmt + 1 }],
        state := .Enabled, unwind_payloads := up }
      pRest mRest TermCont -∗
    PolyStmtsWP κ0 γt γf TermPost tid F
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      (.StorageDead x :: pRest) (mStmt :: mRest) TermCont := by
  cases hst with | storageDead =>
  rw [polyStmtsWP_cons_unfold]
  iintro Htok Hpts Hcont
  inext
  ihave Hsd := swap_lstmt_storageDead_live κ0 γt γf TermPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    callers fr x ty sz al ptr locals' id v rfl hfty hlay hrem hprov $$ [Htok Hpts]
  · iframe Htok Hpts
  iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcont] Hsd
  iintro %th1 %hth1
  subst hth1
  iexists callers,
    { func := fr.func, locals := locals', stack_pop_action := fr.stack_pop_action,
      next_block := fr.next_block, next_stmt := fr.next_stmt, extra := fr.extra },
    callers, fr
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  iexact Hcont

/-- Generic `PolyStmtsWP` step for `.Assign (.Local x) pSrc` when `x` is uninitialized in `LLBCFrame`. -/
private theorem main_polyStmtsWP_assign_loc_uninit
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} {tbl : MonoTables}
    (hFuel : BundleFuelStable X86_64 pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (hwide : Target.WidePtrWf X86_64)
    (κ0 : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (x : Nat) (pty : PolyTyId) (id : AllocId) (ba : Address)
    {rty : ResolvedTy} {sz : Size} {al : Align}
    {pSrc : PolyValueExpr} {mStmt : MiniRust.Statement}
    {pRest : List PolyStatement} {mRest : List MiniRust.Statement}
    (hst : StmtInst X86_64 pc.bundle pc.env.prog tbl κ0.monoEnv (.Assign (.Local x) pSrc) mStmt)
    (hres : κ0.resolvePoly? pty false 64 = .ok rty)
    (hwf : rty.ty.Wf X86_64 pc.env.prog)
    (v_new : LLBCVal) (mv_new : MrValue)
    (hno : v_new.hasOuterLoan = false) (hbot : v_new.hasNoBot = true) (huc : v_new.hasNoOuterUnsafeCell = true)
    (hsized : rty.pointee.layout.isSized = true)
    (hadt : rty.pointee.freeze = true ∨ v_new.hasNoOuterAdt = true)
    (hconc : ⊢@{IProp GF} concretizesPoly κ0 pty v_new mv_new)
    (hown : ⊢@{IProp GF} (evalTyAppPreds κ0 (TyApp.ofPoly κ0 pty)).ownNoAddr γt v_new)
    (hval : ∀ mSrc,
      ValueInst X86_64 pc.bundle pc.env.prog tbl κ0.monoEnv pSrc mSrc →
      ⊢ LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
          mSrc (fun mv mty => iprop(⌜mv = mv_new ∧ mty = rty.ty⌝)))
    (TermCont : Thread (BasicMem X86_64) → IProp GF) :
    localPlace X86_64 fr x id ba rty.ty sz al -∗
    locOwn (GF := GF) γf (.alloc id) pty .bot -∗
    (locOwn (GF := GF) γf (.alloc id) pty v_new -∗
      PolyStmtsWP κ0 γt γf TermPost tid F
        { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }],
          state := .Enabled, unwind_payloads := up }
        pRest mRest TermCont) -∗
    PolyStmtsWP κ0 γt γf TermPost tid F
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      (.Assign (.Local x) pSrc :: pRest) (mStmt :: mRest) TermCont := by
  cases hst with | assign _ _ _ mSrc hdest hsrc =>
  cases hdest with | «local» =>
  rw [polyStmtsWP_cons_unfold]
  iintro #Hloc Hfrag Hcont
  inext
  let th0 : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  let Φ_as : Thread (BasicMem X86_64) → IProp GF := fun th1 =>
    iprop(⌜th1 = th0⌝ ∗ locOwn (GF := GF) γf (.alloc id) pty v_new)
  let P_as : IProp GF :=
    iprop(localPlace X86_64 fr x id ba rty.ty sz al ∗ locOwn (GF := GF) γf (.alloc id) pty .bot)
  have hcur : th0.curFrame = .ret fr := Thread.curFrame_append_singleton ..
  have htr : TyApp.TraitRefsWf X86_64 pc.env.prog (TyApp.ofPoly κ0 pty) := TyApp.traitRefsWf_ofPoly κ0 pty
  have hres_app : TyApp.resolve? X86_64 pc κ0 (TyApp.ofPoly κ0 pty) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ0 pty false 64).trans hres
  have hconc_app : ⊢@{IProp GF} concretizesApp κ0 (TyApp.ofPoly κ0 pty) v_new mv_new 64 := hconc
  have hstep : P_as ⊢@{IProp GF}
      LPlaceWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th0 (.Local ⟨mkName x⟩)
        (fun p_dst ty_dst =>
          LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th0 mSrc
            (fun mv_src ty_src => iprop(∃ id' pty' v_loc ba' sz₀ al₀ hole t_dst rty_dst v_new',
              ⌜ty_dst = rty_dst.ty ∧ ty_dst = ty_src ∧ Target.WidePtrWf X86_64 ∧
                TyApp.TraitRefsWf X86_64 pc.env.prog t_dst ∧
                TyApp.resolve? X86_64 pc κ0 t_dst false 64 = .ok rty_dst ∧
                rty_dst.ty.Wf X86_64 pc.env.prog ∧
                v_new'.hasOuterLoan = false ∧ v_new'.hasNoBot = true ∧ v_new'.hasNoOuterUnsafeCell = true ∧
                rty_dst.pointee.layout.isSized = true ∧ (rty_dst.pointee.freeze = true ∨ v_new'.hasNoOuterAdt = true)⌝ ∗
              alloc_info (T := X86_64) id' .Stack ba' sz₀ al₀ ∗
              HasHolePlace κ0 (TyApp.ofPoly κ0 pty') (stackPlace id' ba') v_loc hole t_dst p_dst .bot ∗
              locOwn (GF := GF) γf (.alloc id') pty' v_loc ∗
              concretizesApp κ0 t_dst v_new' mv_src 64 ∗
              (evalTyAppPreds κ0 t_dst).ownNoAddr γt v_new' ∗
              (∀ v_loc' : LLBCVal,
                ⌜setHole v_loc hole v_new' = some v_loc'⌝ -∗
                locOwn (GF := GF) γf (.alloc id') pty' v_loc' -∗
                Φ_as th0)))) := by
    iintro ⟨#Hloc', Hfrag'⟩
    ihave Hpl := lplace_local (E := ⊤) κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
      th0 fr x id ba rty.ty sz al hcur $$ Hloc'
    iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hfrag'] Hpl
    iintro %p %ty ⟨%hp, %hty⟩
    subst hp hty
    ihave Hv := hval mSrc hsrc
    iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hfrag'] Hv
    iintro %mv %mty ⟨%hmv, %hmty⟩
    subst hmv hmty
    iexists id, pty, .bot, ba, sz, al, [], TyApp.ofPoly κ0 pty, rty, v_new
    isplitr
    · ipureintro; exact ⟨rfl, rfl, hwide, htr, hres_app, hwf, hno, hbot, huc, hsized, hadt⟩
    iunfold localPlace at Hloc'
    icases Hloc' with ⟨_, #Hinfo⟩
    isplitr; · iexact Hinfo
    isplitr; · iapply HasHolePlace_nil
    isplitl [Hfrag']; · iexact Hfrag'
    isplitr; · iapply hconc_app
    isplitr; · iapply hown
    iintro %v' %hset Hfrag''
    have hv' : v' = v_new := by cases hset; rfl
    subst hv'
    isplitr; · ipureintro; rfl
    iexact Hfrag''
  ihave Has := lstmt_assign_loc_uninit_hole hFuel hSemWf κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
    th0 (.Local ⟨mkName x⟩) mSrc Φ_as P_as hstep $$ [Hfrag]
  · isplitr; · iexact Hloc
    iexact Hfrag
  iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcont] Has
  iintro %th1 ⟨%hth1, Hfrag'⟩
  rw [hth1]
  iexists callers, fr, callers, fr
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [th0]
  iapply Hcont
  iexact Hfrag'

/-- Generic `PolyStmtsWP` step for `.Assign (.Local r) (.AddrOf (.Local x) refMutP)`. -/
private theorem main_polyStmtsWP_assign_addrOf_mut
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} {tbl : MonoTables}
    (hFuel : BundleFuelStable X86_64 pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (hwide : Target.WidePtrWf X86_64)
    (κ0 : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (r x : Nat) (refMutP pty : PolyTyId)
    (id_r : AllocId) (ba_r : Address) (rty_ref : ResolvedTy) {sz_r : Size} {al_r : Align}
    (id_x : AllocId) (ba_x : Address) {rty_x : ResolvedTy} {sz_x : Size} {al_x : Align}
    (v_x : LLBCVal)
    {pRest : List PolyStatement} {mStmt : MiniRust.Statement} {mRest : List MiniRust.Statement}
    (hst : StmtInst X86_64 pc.bundle pc.env.prog tbl κ0.monoEnv (.Assign (.Local r) (.AddrOf (.Local x) refMutP)) mStmt)
    (hty_ref : rty_ref.ty = .Ptr (.Ref .Mutable rty_x.pointee))
    (hres_ref : κ0.resolvePoly? refMutP false 64 = .ok rty_ref)
    (hres_x : κ0.resolvePoly? pty false 64 = .ok rty_x)
    (hwf_ref : rty_ref.ty.Wf X86_64 pc.env.prog)
    (hlay_x : rty_x.ty.layout? X86_64 = some (.Sized sz_x al_x))
    (hpt_x : rty_x.pointee.layout = .Sized sz_x al_x)
    (hinh_x : rty_x.pointee.inhabited = true)
    (hba_pos : 0 < ba_x) (hend_inb : SpecInt.inBounds (ba_x + sz_x.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (hal_ok : al_x.isAligned ba_x = true)
    (hsz_inb : SpecInt.inBounds sz_x.bytes .Signed (Target.ptrSize X86_64) = true)
    (hno : v_x.hasOuterLoan = false) (hbot : v_x.hasNoBot = true) (huc : v_x.hasNoOuterUnsafeCell = true)
    (hadt_x : rty_x.pointee.freeze = true ∨ v_x.hasNoOuterAdt = true)
    (hfty_r : fr.func.locals.get ⟨mkName r⟩ = some rty_ref.ty)
    (hget_r : fr.locals.get ⟨mkName r⟩ = some { addr := ba_r, provenance := some (id_r, ()) })
    (TermCont : Thread (BasicMem X86_64) → IProp GF) :
    alloc_info (T := X86_64) id_r .Stack ba_r sz_r al_r -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_r ba_r) (.own 1) rty_ref.ty -∗
    localPlace X86_64 fr x id_x ba_x rty_x.ty sz_x al_x -∗
    locOwn (GF := GF) γf (.alloc id_x) pty v_x -∗
    (∀ ℓ : Loan,
      (ℓ ↦addr stackPlace id_x ba_x) -∗
      locOwn (GF := GF) γf (.alloc id_x) pty (.loanMut ℓ) -∗
      (ℓ ↦mut[κ0, γt, pty] v_x) -∗
      live_place_inbounds X86_64 (stackPlace id_x ba_x) sz_x -∗
      live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr (stackPlace id_x ba_x).ptr) rty_ref.ty -∗
      PolyStmtsWP κ0 γt γf TermPost tid F
        { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }],
          state := .Enabled, unwind_payloads := up }
        pRest mRest TermCont) -∗
    PolyStmtsWP κ0 γt γf TermPost tid F
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      (.Assign (.Local r) (.AddrOf (.Local x) refMutP) :: pRest) (mStmt :: mRest) TermCont := by
  cases hst with | assign _ _ _ _ hdest hsrc =>
  cases hdest with | «local» =>
  cases hsrc with | addrOf _ _ _ mPtrTy hpl hpt =>
  cases hpl with | «local» =>
  let th0 : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  let Φ_as : Thread (BasicMem X86_64) → IProp GF := fun th1 =>
    iprop(⌜th1 = th0⌝ ∗
      ∃ ℓ : Loan, (ℓ ↦addr stackPlace id_x ba_x) ∗
        locOwn (GF := GF) γf (.alloc id_x) pty (.loanMut ℓ) ∗
        (ℓ ↦mut[κ0, γt, pty] v_x) ∗
        live_place_inbounds X86_64 (stackPlace id_x ba_x) sz_x ∗
        live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr (stackPlace id_x ba_x).ptr) rty_ref.ty)
  let P_as : IProp GF :=
    iprop(alloc_info (T := X86_64) id_r .Stack ba_r sz_r al_r ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_r ba_r) (.own 1) rty_ref.ty ∗
      localPlace X86_64 fr x id_x ba_x rty_x.ty sz_x al_x ∗
      locOwn (GF := GF) γf (.alloc id_x) pty v_x)
  have hcur : th0.curFrame = .ret fr := Thread.curFrame_append_singleton ..
  have hres_ref_ty : MiniRust.Poly.resolvePolyTy? X86_64 pc.bundle κ0.monoEnv refMutP = .ok rty_ref.ty := by
    unfold MiniRust.Poly.resolvePolyTy?
    have hr : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutP false 64 = .ok rty_ref := hres_ref
    simp only [hr, Functor.map, Except.map]
  have hmptr : mPtrTy = .Ref .Mutable rty_x.pointee := by
    rw [hres_ref_ty, hty_ref] at hpt
    simp only [Except.ok.injEq, Ty.Ptr.injEq] at hpt
    exact hpt.symm
  subst hmptr
  rw [polyStmtsWP_cons_unfold]
  iintro #Hinfo_r Hpts_r #Hloc_x Hfrag_x Hcont
  inext
  have hstep : P_as ⊢@{IProp GF}
      LPlaceWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th0 (.Local ⟨mkName r⟩)
        (fun p ty_dst =>
          LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th0
            (.AddrOf (.Local ⟨mkName x⟩) (.Ref .Mutable rty_x.pointee))
            (fun mv ty_src =>
              iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf X86_64 ∧ ty_dst.Wf X86_64 pc.env.prog⌝ ∗
                live_place_pts_uninit X86_64 pc.env p (.own 1) ty_dst ∗
                val_valid X86_64 pc.env mv ty_dst ∗
                (live_place_pts X86_64 pc.env p (.own 1) mv ty_dst -∗ Φ_as th0)))) := by
    iintro ⟨#Hinfo_r', Hpts_r', #Hloc_x', Hfrag_x'⟩
    have hloc_r : alloc_info (T := X86_64) id_r .Stack ba_r sz_r al_r ⊢@{IProp GF}
        localPlace X86_64 fr r id_r ba_r rty_ref.ty sz_r al_r := by
      iintro #Hi
      unfold localPlace
      isplitr; · ipureintro; exact ⟨hfty_r, hget_r⟩
      iexact Hi
    ihave #Hloc_r := hloc_r $$ Hinfo_r'
    ihave Hpl_r := lplace_local (E := ⊤) κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
      th0 fr r id_r ba_r rty_ref.ty sz_r al_r hcur $$ Hloc_r
    iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hpts_r' Hfrag_x'] Hpl_r
    iintro %p_r %ty_r ⟨%hp_r, %hty_r⟩
    subst hp_r hty_r
    ihave Hval := main_lval_addrOf_local_mut hFuel hSemWf κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
      th0 fr x id_x ba_x pty v_x
      hcur hres_x hlay_x hpt_x hinh_x hba_pos hend_inb hal_ok hsz_inb hno hbot huc hadt_x $$ [Hfrag_x']
    · isplitr; · iexact Hloc_x'
      iexact Hfrag_x'
    iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hpts_r'] Hval
    iintro %mv %mty ⟨%ℓ, ⟨%hmv, %hmty⟩, #Haddr, Hfrag_x'', Hmut, #Hinb⟩
    subst hmv hmty
    isplitr; · ipureintro; exact ⟨hty_ref, hwide, hwf_ref⟩
    isplitl [Hpts_r']
    · rw [hty_ref]; iexact Hpts_r'
    isplitr
    · rw [hty_ref]
      unfold val_valid ptr_valid
      have ⟨hba_inb, hnz⟩ := main_inbounds_of_alloc_end hba_pos hend_inb
      have hmeta : rty_x.pointee.layout.metaKind = .None := by rw [hpt_x]; rfl
      have hcomp_sz : pc.env.computeSize rty_x.pointee.layout none = .ret sz_x := by
        rw [hpt_x]; rfl
      have hcomp_al : pc.env.computeAlign rty_x.pointee.layout none = .ret al_x := by
        rw [hpt_x]; rfl
      dsimp only [stackPlace, PtrType.metaKind, PtrType.safePointee]
      rw [hmeta]
      isplitr; · ipureintro; exact hba_inb
      isplitr; · ipureintro; trivial
      iexists sz_x, al_x
      ipureintro
      exact ⟨hcomp_sz, hcomp_al, hsz_inb, hnz, hal_ok, hinh_x⟩
    · iintro Hpts_r''
      isplitr; · ipureintro; rfl
      iexists ℓ
      rw [hty_ref]
      iframe Haddr Hfrag_x'' Hmut Hinb Hpts_r''
  ihave Has := lstmt_assign_uninit_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
    th0 (.Local ⟨mkName r⟩) (.AddrOf (.Local ⟨mkName x⟩) (.Ref .Mutable rty_x.pointee)) Φ_as P_as hstep $$
    [Hpts_r Hfrag_x]
  · isplitr; · iexact Hinfo_r
    isplitl [Hpts_r]; · iexact Hpts_r
    isplitr; · iexact Hloc_x
    iexact Hfrag_x
  iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcont] Has
  iintro %th1 ⟨%hth1, %ℓ, #Haddr, Hfrag_x', Hmut, #Hinb, Hpts_r'⟩
  rw [hth1]
  iexists callers, fr, callers, fr
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [th0]
  ihave Hc := Hcont $$ %ℓ Haddr Hfrag_x' Hmut Hinb
  iapply Hc
  iexact Hpts_r'

/-- Pure helper unpacking `StmtInst` for `.Assign (.Local x) (.Tuple [] unitId)`. -/
private theorem main_stmtInst_assign_unit_eq
    {pc : ProgCtx X86_64} {tbl : MonoTables} {monoEnv : MonoEnv}
    {x : Nat} {mStmt : MiniRust.Statement} {r_unit : ResolvedTy}
    (hst : StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.Assign (.Local x) (.Tuple [] unitId)) mStmt)
    (hres : MiniRust.Poly.resolvePoly? X86_64 pc.bundle monoEnv unitId false 64 = .ok r_unit) :
    mStmt = .Assign (.Local ⟨mkName x⟩) (.Tuple [] r_unit.ty) := by
  cases hst with | assign _ _ _ _ hdest hsrc =>
  cases hdest with | «local» =>
  cases hsrc with | tuple _ _ _ mTy hrt hvl =>
  cases hvl with | nil =>
  have hres_ty_unit : MiniRust.Poly.resolvePolyTy? X86_64 pc.bundle monoEnv unitId = .ok r_unit.ty := by
    unfold MiniRust.Poly.resolvePolyTy?
    have hr : MiniRust.Poly.resolvePoly? X86_64 pc.bundle monoEnv unitId false 64 = .ok r_unit := hres
    simp only [hr, Functor.map, Except.map]
  rw [hres_ty_unit] at hrt
  cases hrt
  rfl

/-- Generic `LValWP` step for empty unit tuple `.Tuple [] r_unit.ty`. -/
private theorem main_lval_unit_tuple
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ0 : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (th0 : Thread (BasicMem X86_64)) (ty : MiniRust.Ty) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th0 (.Tuple [] ty)
        (fun mv mty => iprop(⌜mv = .Tuple [] ∧ mty = ty⌝)) := by
  refine lval_tuple κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th0 [] ty _ _ ?_
  iintro _
  ihave Hnil := LValListWP_nil κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th0 $$ []
  · itrivial
  iapply (LValListWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hnil
  iintro %vals %hvals; subst hvals; ipureintro; exact ⟨rfl, rfl⟩

/-- Generic `PolyStmtsWP` step for `.Assign (.Local x) (.Tuple [] unitId)` when `x` is uninitialized (`live_place_pts_uninit`). -/
private theorem main_polyStmtsWP_assign_unit_local
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} {tbl : MonoTables}
    (hwide : Target.WidePtrWf X86_64)
    (κ0 : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (x : Nat) (id : AllocId) (ba : Address) {r_unit : ResolvedTy} {sz : Size} {al : Align}
    {pRest : List PolyStatement} {mStmt : MiniRust.Statement} {mRest : List MiniRust.Statement}
    (hst : StmtInst X86_64 pc.bundle pc.env.prog tbl κ0.monoEnv (.Assign (.Local x) (.Tuple [] unitId)) mStmt)
    (hres : κ0.resolvePoly? unitId false 64 = .ok r_unit)
    (hunit_ty : r_unit.ty = MiniRust.unitTy)
    (hfty : fr.func.locals.get ⟨mkName x⟩ = some r_unit.ty)
    (hget : fr.locals.get ⟨mkName x⟩ = some { addr := ba, provenance := some (id, ()) })
    (TermCont : Thread (BasicMem X86_64) → IProp GF) :
    stackSlotTok X86_64 id .Stack ba sz al -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id ba) (.own 1) r_unit.ty -∗
    (stackSlotTok X86_64 id .Stack ba sz al -∗
      live_place_pts X86_64 pc.env (stackPlace id ba) (.own 1) (.Tuple []) r_unit.ty -∗
      PolyStmtsWP κ0 γt γf TermPost tid F
        { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }],
          state := .Enabled, unwind_payloads := up }
        pRest mRest TermCont) -∗
    PolyStmtsWP κ0 γt γf TermPost tid F
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      (.Assign (.Local x) (.Tuple [] unitId) :: pRest) (mStmt :: mRest) TermCont := by
  have hmStmt : mStmt = .Assign (.Local ⟨mkName x⟩) (.Tuple [] r_unit.ty) :=
    main_stmtInst_assign_unit_eq hst hres
  subst hmStmt
  rw [polyStmtsWP_cons_unfold]
  iintro Htok Hpts_u Hcont
  inext
  let th0 : Thread (BasicMem X86_64) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  let P_as : IProp GF := iprop(stackSlotTok X86_64 id .Stack ba sz al ∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id ba) (.own 1) r_unit.ty)
  let Φ_as : Thread (BasicMem X86_64) → IProp GF := fun th1 =>
    iprop(⌜th1 = th0⌝ ∗ stackSlotTok X86_64 id .Stack ba sz al ∗
      live_place_pts X86_64 pc.env (stackPlace id ba) (.own 1) (.Tuple []) r_unit.ty)
  have hcur : th0.curFrame = .ret fr := Thread.curFrame_append_singleton ..
  have hwf_unit : r_unit.ty.Wf X86_64 pc.env.prog := κ0.resolvePoly?_ty_wf hres
  have hstep : P_as ⊢@{IProp GF}
      LPlaceWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th0 (.Local ⟨mkName x⟩)
        (fun p ty_dst =>
          LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th0 (.Tuple [] r_unit.ty)
            (fun mv ty_src =>
              iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf X86_64 ∧ ty_dst.Wf X86_64 pc.env.prog⌝ ∗
                live_place_pts_uninit X86_64 pc.env p (.own 1) ty_dst ∗
                val_valid X86_64 pc.env mv ty_dst ∗
                (live_place_pts X86_64 pc.env p (.own 1) mv ty_dst -∗ Φ_as th0)))) := by
    iintro ⟨Htok', Hpts_u'⟩
    icases stackSlotTok_extract_info id .Stack ba sz al $$ Htok' with ⟨Htok', #Hinfo⟩
    have hloc_mk : alloc_info (T := X86_64) id .Stack ba sz al ⊢@{IProp GF}
        localPlace X86_64 fr x id ba r_unit.ty sz al := by
      iintro #Hi
      unfold localPlace
      isplitr; · ipureintro; exact ⟨hfty, hget⟩
      iexact Hi
    ihave #Hloc := hloc_mk $$ Hinfo
    ihave Hpl := lplace_local (E := ⊤) κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
      th0 fr x id ba r_unit.ty sz al hcur $$ Hloc
    iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Htok' Hpts_u'] Hpl
    iintro %p0 %ty0 ⟨%hp0, %hty0⟩
    subst hp0 hty0
    ihave Hlt := main_lval_unit_tuple κ0 γt γf TermPost tid th0 r_unit.ty $$ []
    · itrivial
    iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Htok' Hpts_u'] Hlt
    iintro %mv %mty ⟨%hmv, %hmty⟩
    subst hmv hmty
    isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_unit⟩
    isplitl [Hpts_u']; · iexact Hpts_u'
    isplitr
    · rw [hunit_ty]; iapply swap_val_valid_unit; itrivial
    · iintro Hpts_f
      isplitr; · ipureintro; rfl
      iframe Htok' Hpts_f
  ihave Has := lstmt_assign_uninit_live κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
    th0 (.Local ⟨mkName x⟩) (.Tuple [] r_unit.ty) Φ_as P_as hstep $$ [Htok Hpts_u]
  · isplitl [Htok]; · iexact Htok
    iexact Hpts_u
  iapply (LStmtWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcont] Has
  iintro %th1 ⟨%hth1, Htok', Hpts'⟩
  rw [hth1]
  iexists callers, fr, callers, fr
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [th0]
  iapply Hcont $$ Htok' Hpts'

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem main_specMap_insertOnly_cons {K V : Type} [Ord K] (k : K) (v : V)
    (ek : K) (ev : V) (tl : List (K × V)) :
    ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries =
      match compare k ek with
      | .lt => (k, v) :: (ek, ev) :: tl
      | .eq => (k, v) :: tl
      | .gt => (ek, ev) :: ((SpecMap.mk tl).insertOnly k v).entries := by
  unfold SpecMap.insertOnly SpecMap.insert
  dsimp only
  conv => lhs; arg 1; whnf
  cases compare k ek <;> rfl

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem main_specMap_remove_cons {K V : Type} [Ord K] (k : K)
    (ek : K) (ev : V) (tl : List (K × V)) :
    (SpecMap.mk ((ek, ev) :: tl)).remove k =
      match compare k ek with
      | .lt => (none, ⟨(ek, ev) :: tl⟩)
      | .eq => (some ev, ⟨tl⟩)
      | .gt =>
        let res := (SpecMap.mk tl).remove k
        (res.1, ⟨(ek, ev) :: res.2.entries⟩) := by
  unfold SpecMap.remove
  dsimp only
  conv => lhs; arg 1; arg 1; whnf
  conv => lhs; arg 2; arg 1; arg 1; whnf
  cases compare k ek <;> rfl

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem main_specMap_remove_insertOnly_of_not_mem {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hnot : ∀ p ∈ m.entries, p.1 ≠ k) :
    (m.insertOnly k v).remove k = (some v, m) := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    change (SpecMap.mk [(k, v)]).remove k = (some v, ⟨[]⟩)
    rw [main_specMap_remove_cons, Std.ReflOrd.compare_self]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hne : ek ≠ k := hnot (ek, ev) (List.mem_cons_self ..)
    have hnot_tl : ∀ p ∈ tl, p.1 ≠ k := fun p hp => hnot p (List.mem_cons_of_mem _ hp)
    have hih := ih hnot_tl
    have hins : ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v) =
        SpecMap.mk (((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries) := rfl
    rw [hins, main_specMap_insertOnly_cons]
    cases hcmp : compare k ek with
    | lt => rw [main_specMap_remove_cons, Std.ReflOrd.compare_self]
    | eq => exact absurd (Std.LawfulEqOrd.eq_of_compare hcmp).symm hne
    | gt =>
      rw [main_specMap_remove_cons, hcmp]
      dsimp only
      have hsub : SpecMap.mk ((SpecMap.mk tl).insertOnly k v).entries = (SpecMap.mk tl).insertOnly k v := rfl
      rw [hsub, hih]

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem main_specMap_get_none_of_not_mem {K V : Type} [Ord K]
    [Std.LawfulEqOrd K] (m : SpecMap K V) (k : K) (hnot : ∀ p ∈ m.entries, p.1 ≠ k) :
    m.get k = none := by
  cases m with | mk entries =>
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hne : ek ≠ k := hnot (ek, ev) (List.mem_cons_self ..)
    have hnc : (compare ek k == .eq) = false := by
      cases h : compare ek k <;> simp
      exact absurd (Std.LawfulEqOrd.eq_of_compare h) hne
    unfold SpecMap.get
    dsimp only
    simp only [List.find?_cons, hnc]
    exact ih (fun p hp => hnot p (List.mem_cons_of_mem _ hp))

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem main_specMap_get_insertOnly_eq {K V : Type} [Ord K]
    [Std.LawfulEqOrd K] [Std.ReflOrd K] (m : SpecMap K V) (k : K) (v : V) :
    (m.insertOnly k v).get k = some v := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    have hnil : ({ entries := ([] : List (K × V)) } : SpecMap K V).insertOnly k v = { entries := [(k, v)] } := rfl
    rw [hnil]
    unfold SpecMap.get
    simp [Std.ReflOrd.compare_self]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hins := main_specMap_insertOnly_cons k v ek ev tl
    unfold SpecMap.get at ih ⊢
    rw [hins]
    cases hc : compare k ek with
    | lt => simp [Std.ReflOrd.compare_self]
    | eq => simp [Std.ReflOrd.compare_self]
    | gt =>
      have hne : (compare ek k == .eq) = false := by
        cases hce : compare ek k <;> simp
        have heq := Std.LawfulEqOrd.eq_of_compare hce
        subst heq; simp [Std.ReflOrd.compare_self] at hc
      simp only [List.find?_cons, hne]
      exact ih

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem main_specMap_get_insertOnly_ne {K V : Type} [Ord K]
    [Std.LawfulEqOrd K] (m : SpecMap K V) (k k' : K) (v : V) (hne : k ≠ k') :
    (m.insertOnly k v).get k' = m.get k' := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    have hnil : ({ entries := ([] : List (K × V)) } : SpecMap K V).insertOnly k v = { entries := [(k, v)] } := rfl
    rw [hnil]
    have hnc : (compare k k' == .eq) = false := by
      cases h : compare k k' <;> simp
      exact absurd (Std.LawfulEqOrd.eq_of_compare h) hne
    unfold SpecMap.get
    simp [hnc]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hins := main_specMap_insertOnly_cons k v ek ev tl
    unfold SpecMap.get at ih ⊢
    rw [hins]
    have hnc_k : (compare k k' == .eq) = false := by
      cases h : compare k k' <;> simp
      exact absurd (Std.LawfulEqOrd.eq_of_compare h) hne
    cases hc : compare k ek with
    | lt => simp [hnc_k]
    | eq =>
      have hke : k = ek := Std.LawfulEqOrd.eq_of_compare hc
      subst hke; simp [hnc_k]
    | gt =>
      cases hce : compare ek k' with
      | lt => simp [hce, ih]
      | eq => simp [hce]
      | gt => simp [hce, ih]

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem main_specMap_not_mem_insertOnly {K V : Type} [Ord K]
    [Std.LawfulEqOrd K] (m : SpecMap K V) (k k' : K) (v : V)
    (hne : k ≠ k') (hnot : ∀ p ∈ m.entries, p.1 ≠ k') :
    ∀ p ∈ (m.insertOnly k v).entries, p.1 ≠ k' := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    intro p hp
    change p ∈ [(k, v)] at hp
    simp only [List.mem_singleton] at hp
    subst hp; exact hne
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hins : ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries = _ :=
      main_specMap_insertOnly_cons k v ek ev tl
    rw [hins]
    have hek : ek ≠ k' := hnot (ek, ev) (List.mem_cons_self ..)
    have htl := ih (fun p hp => hnot p (List.mem_cons_of_mem _ hp))
    cases compare k ek with
    | lt =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hne
      · exact hnot p hp'
    | eq =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hne
      · exact hnot p (List.mem_cons_of_mem _ hp')
    | gt =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hek
      · exact htl p hp'

/-- Load a `&mut` local variable `r` (`(.Ptr (stackPlace id_x ba_x).ptr, .Ptr (.Ref .Mutable pointee))`)
    inside `LValWP` by temporarily peeking into `(ℓ ↦mut[κ_c, γt, pty_c] v_x)`. -/
private theorem main_lval_load_refMut
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (hFuel : BundleFuelStable X86_64 pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ0 κ_c : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64))
    (r : Nat) (id_r : AllocId) (ba_r : Address) (pointee : PointeeInfo) (sz_r : Size) (al_r : Align)
    (id_x : AllocId) (ba_x : Address) (pty_c : PolyTyId) (ℓ : Loan) (v_x : LLBCVal)
    {rty_c : ResolvedTy} {sz_x : Size} {al_x : Align}
    (hcur : self.curFrame = .ret fr)
    (hwf_ref : (MiniRust.Ty.Ptr (.Ref .Mutable pointee)).Wf X86_64 pc.env.prog)
    (hres_c : κ_c.resolvePoly? pty_c false 64 = .ok rty_c)
    (hlay_c : rty_c.ty.layout? X86_64 = some (.Sized sz_x al_x))
    (hpt_c : pointee.layout = .Sized sz_x al_x)
    (hno : v_x.hasOuterLoan = false) (hbot : v_x.hasNoBot = true) (huc : v_x.hasNoOuterUnsafeCell = true)
    (hsized_c : rty_c.pointee.layout.isSized = true)
    (hadt_c : rty_c.pointee.freeze = true ∨ v_x.hasNoOuterAdt = true) :
    localPlace X86_64 fr r id_r ba_r (.Ptr (.Ref .Mutable pointee)) sz_r al_r -∗
    live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1)
      (.Ptr (stackPlace id_x ba_x).ptr) (.Ptr (.Ref .Mutable pointee)) -∗
    (ℓ ↦addr stackPlace id_x ba_x) -∗
    (ℓ ↦mut[κ_c, γt, pty_c] v_x) -∗
    live_place_inbounds X86_64 (stackPlace id_x ba_x) sz_x -∗
    LValWP κ0 γt γf SpawnOblig TermPost tid ⊤ F F self (.Load (.Local ⟨mkName r⟩))
      (fun mv mty =>
        iprop(⌜mv = .Ptr (stackPlace id_x ba_x).ptr ∧ mty = .Ptr (.Ref .Mutable pointee)⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1)
            (.Ptr (stackPlace id_x ba_x).ptr) (.Ptr (.Ref .Mutable pointee)) ∗
          (ℓ ↦mut[κ_c, γt, pty_c] v_x))) := by
  iintro #Hloc_r Hpts_r #Haddr_x Hmut_x #Hinb_x
  have hcomp_sz : pc.env.computeSize pointee.layout (stackPlace id_x ba_x).ptr.metadata = .ret sz_x := by
    change pc.env.computeSize pointee.layout none = .ret sz_x
    rw [hpt_c]; rfl
  have hDeref : (iprop((ℓ ↦addr stackPlace id_x ba_x) ∗
      live_place_inbounds X86_64 (stackPlace id_x ba_x) sz_x ∗
      (ℓ ↦mut[κ_c, γt, pty_c] v_x))) ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr (stackPlace id_x ba_x).ptr)
        (.Ptr (.Ref .Mutable pointee))).run) @>
        langH X86_64 SpawnOblig NoErrPost; ⊤
        {{ fun () => iprop((ℓ ↦addr stackPlace id_x ba_x) ∗
            live_place_inbounds X86_64 (stackPlace id_x ba_x) sz_x ∗
            (ℓ ↦mut[κ_c, γt, pty_c] v_x)) }} := by
    iintro ⟨#Ha, #Hi, Hmut⟩
    iunfold loanMutTok at Hmut
    icases Hmut with ⟨%p', #Haddr', Hplace⟩
    icases loanAddrTok_agree_wand (GF := GF) $$ Ha Haddr' with %hp_eq
    subst hp_eq
    icases (ownValPlace_iff_ownVal hFuel hSemWf κ_c hres_c hsized_c γt (stackPlace id_x ba_x) v_x hno hbot huc hadt_c).mp $$
      Hplace with ⟨%mv_x, Hpts_x, #Hconc_x, Hno_x⟩
    ihave Hchk := iwp_checkValueDerefLang_ptr_live SpawnOblig NoErrPost tid (Ms := ⊤) pc.env
      (stackPlace id_x ba_x) (.own 1) mv_x rty_c.ty (.Ref .Mutable pointee) pointee sz_x al_x
      rfl hcomp_sz hlay_c $$ [Hpts_x]
    · isplitl [Hpts_x]; · iexact Hpts_x
      iexact Hi
    iapply wpi_wand $$ Hchk
    iintro %_ Hpts_x'
    ihave Hplace' := (ownValPlace_iff_ownVal hFuel hSemWf κ_c hres_c hsized_c γt (stackPlace id_x ba_x) v_x hno hbot huc hadt_c).mpr $$
      [Hpts_x' Hno_x]
    · iexists mv_x; isplitl [Hpts_x']; · iexact Hpts_x'
      isplitr; · iexact Hconc_x
      iexact Hno_x
    ihave Hmut' := (loanMutTok_of_place κ_c γt) $$ Ha Hplace'
    isplitr; · iexact Ha
    isplitr; · iexact Hi
    iexact Hmut'
  ihave Hlv := (lval_load_local_live κ0 γt γf SpawnOblig TermPost tid self fr r id_r ba_r
    (.Ptr (.Ref .Mutable pointee)) sz_r al_r (.own 1) (.Ptr (stackPlace id_x ba_x).ptr)
    (iprop((ℓ ↦addr stackPlace id_x ba_x) ∗ live_place_inbounds X86_64 (stackPlace id_x ba_x) sz_x ∗
      (ℓ ↦mut[κ_c, γt, pty_c] v_x))) hcur hwf_ref hDeref) $$ Hloc_r Hpts_r [Hmut_x]
  · isplitr; · iexact Haddr_x
    isplitr; · iexact Hinb_x
    iexact Hmut_x
  iapply (LValWP_wand κ0 γt γf SpawnOblig TermPost tid) $$ [] Hlv
  iintro %mv %mty ⟨%hmv, Hpts_r', ⟨_, _, Hmut'⟩⟩
  isplitr; · ipureintro; exact hmv
  iframe Hpts_r' Hmut'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Build `concretizesPoly` and `ownValNoAddr` at `&mut inner` (`refMutP`) from `(ℓ ↦addr p)`,
    `ownValPlace κ_c γt p inner v_in`, and `val_valid`. -/
private theorem main_refMut_arg_facts
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ_c : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId)
    (refMutP inner : PolyTyId) (p : MrPlace) (ℓ : Loan) (v_in : LLBCVal)
    {r_ref : ResolvedTy}
    (hgp_ref : getPolyTy? pc.bundle refMutP = .ok (.Ref .Mutable inner))
    (hres_ref : κ_c.resolvePoly? refMutP false 64 = .ok r_ref) :
    (ℓ ↦addr p) -∗
    ownValPlace κ_c γt p inner v_in -∗
    val_valid X86_64 pc.env (.Ptr p.ptr) r_ref.ty -∗
      concretizesPoly κ_c refMutP (.borrowMut ℓ v_in) (.Ptr p.ptr) ∗
      ownValNoAddr κ_c γt refMutP (.borrowMut ℓ v_in) := by
  iintro #Haddr Hplace Hvv
  have hres_ref_app : TyApp.resolve? X86_64 pc κ_c (TyApp.ofPoly κ_c refMutP) false 64 = .ok r_ref :=
    (TyApp.resolve?_ofPoly pc κ_c refMutP false 64).trans hres_ref
  have hrl := resolveList?_ofPoly_base κ_c
  have htrs := resolveTraitArgs?_ofPoly_clause κ_c
  have hconc_rw : concretizesPoly κ_c refMutP (.borrowMut ℓ v_in) (.Ptr p.ptr) =
      iprop(∃ p' : MrPlace, ⌜(Value.Ptr p.ptr : MrValue) = .Ptr p'.ptr⌝ ∗ (ℓ ↦addr p') ∗
        val_valid X86_64 pc.env (.Ptr p'.ptr) r_ref.ty) := by
    unfold concretizesPoly concretizesApp concretizesPolyApp
    simp only [TyApp.polyWith_true]
    dsimp only [TyApp.ofPoly] at hres_ref_app ⊢
    rw [hres_ref_app, hrl, htrs, hgp_ref]
  have hna_rw : ownValNoAddr κ_c γt refMutP (.borrowMut ℓ v_in) =
      iprop(∃ p' : MrPlace, (ℓ ↦addr p') ∗ ownValPlace κ_c γt p' inner v_in) := by
    unfold ownValNoAddr ownValPlace
    exact evalTyAppPreds_poly_ownNoAddr_refMut κ_c hres_ref_app hrl htrs hgp_ref γt ℓ v_in
  isplitl [Hvv]
  · rw [hconc_rw]
    iexists p
    isplitr; · ipureintro; rfl
    isplitr; · iexact Haddr
    iexact Hvv
  · rw [hna_rw]
    iexists p
    isplitr; · iexact Haddr
    iexact Hplace

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem instCtx_monoEnv_dynKeysNorm_empty
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    (htys : κ.tyArgs = []) (htrs : κ.traitArgs = []) :
    EnvDynKeysNorm κ.monoEnv := by
  refine EnvDynKeysNorm.of_empty_parents rfl (fun r hr => ?_) (fun tr htr => ?_) (fun _ h => by cases h)
  · simp [InstCtx.monoEnv, htys] at hr
  · simp [InstCtx.monoEnv, htrs] at htr

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem monoEnv_singleton_dynKeysNorm
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ0 : InstCtx X86_64 GF pc sem)
    (harg_nil : κ0.tyArgs = []) (htr_nil : κ0.traitArgs = [])
    (id : PolyTyId) (r : ResolvedTy) (hres : κ0.resolvePoly? id false 64 = .ok r) :
    EnvDynKeysNorm { tyArgs := [r], constArgs := [], traitArgs := [] } := by
  have hr := resolvePoly?_dynKeysNorm X86_64 pc.bundle κ0.monoEnv
    (instCtx_monoEnv_dynKeysNorm_empty κ0 harg_nil htr_nil) id false 64 true true r hres
  refine EnvDynKeysNorm.of_empty_parents rfl (fun r' hr' => ?_) (fun _ h => by simp at h) (fun _ h => by cases h)
  simp only [List.mem_singleton] at hr'; subst hr'; exact hr

/-- Instantiation helper for `match_option<u32>` matching `main_optU32_to_optTv0_ownValPlace`'s `κ_opt`. -/
private theorem main_inst_matchOpt_u32
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (TermPost : TerminationInfo → IProp GF)
    (_SwapGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → Loan → LLBCVal → LLBCVal → IProp GF)
    (OptGuard : InstCtx X86_64 GF pc sem → LLBCThreadId → Loan → LLBCVal → IProp GF)
    (tbl : MonoTables)
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (hwide : Target.WidePtrWf X86_64)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hSemPredsWf : SemCtxPredsWf sem)
    (hSemOwnWf : SemCtxOwnValWf sem)
    (hShareWf : SemCtxShareWf sem)
    (κ0 : InstCtx X86_64 GF pc sem)
    (harg_nil : κ0.tyArgs = []) (htr_nil : κ0.traitArgs = [])
    (r_u32 : ResolvedTy) (hres_u32 : κ0.resolvePoly? u32Id false 64 = .ok r_u32)
    (fnName : FnName) (func : Function)
    (hkey : tbl.fnOfKey { funId := matchOptFunId, env := { tyArgs := [r_u32], constArgs := [], traitArgs := [] } } = some fnName)
    (hfn : pc.env.prog.functions.get fnName = some func)
    (_hinst_swap : ∀ (κ : InstCtx X86_64 GF pc sem) (fnName : FnName) (func : Function),
      EnvDynKeysNorm κ.monoEnv →
      tbl.fnOfKey { funId := swapFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl swapPolyFun κ.monoEnv func)
    (hinst_opt : ∀ (κ : InstCtx X86_64 GF pc sem) (fnName : FnName) (func : Function),
      EnvDynKeysNorm κ.monoEnv →
      tbl.fnOfKey { funId := matchOptFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl matchOptPolyFun κ.monoEnv func) :
    let hresList : [u32Id].mapM (fun pty => κ0.resolvePoly? pty false 64) = .ok [r_u32] := by
      rw [List.mapM_cons, List.mapM_nil, hres_u32]; rfl
    let hshList : ∀ pty ∈ [u32Id], ShareablePoly κ0 pty := fun pty hp => by
      simp only [List.mem_singleton] at hp; subst hp; exact u32Id_shareable hpoly κ0
    let κ_opt := buildCalleeInstCtx hFuel hSemPredsWf hSemOwnWf hShareWf κ0 [u32Id] [r_u32] hresList hshList [] []
    ∃ (I : SemTyInterp X86_64 GF pc) (hI : κ_opt.tyArgs = [I]),
      ⊢@{IProp GF}
        lfn_spec pc TermPost func
          ((matchOptionPolySpec pc sem OptGuard).spec κ_opt ⟨I, hI, rfl, rfl⟩) := by
  intro hresList hshList κ_opt
  have hmono : κ_opt.monoEnv = { tyArgs := [r_u32], constArgs := [], traitArgs := [] } := by
    simpa using buildCalleeInstCtx_monoEnv hFuel hSemPredsWf hSemOwnWf hShareWf κ0
      [u32Id] [r_u32] hresList hshList [] []
  have hlen : κ_opt.tyArgs.length = 1 := by
    have hm := congrArg (fun m => m.tyArgs.length) hmono
    simpa [InstCtx.monoEnv] using hm
  obtain ⟨I, hI⟩ := List.length_eq_one_iff.mp hlen
  refine ⟨I, hI, ?_⟩
  have hκ_norm : EnvDynKeysNorm κ_opt.monoEnv :=
    hmono ▸ monoEnv_singleton_dynKeysNorm κ0 harg_nil htr_nil u32Id r_u32 hres_u32
  have hstd := hinst_opt κ_opt fnName func hκ_norm (hmono ▸ hkey) hfn
  iapply (matchOptionPolySpec_verified TermPost OptGuard hFuel hSemOwnWf κ_opt tbl func ⟨I, hI, rfl, rfl⟩ hstd)
  ipureintro; exact ⟨hpoly, hadts, hwide⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Symbolic-`fuel` resolution of `.Ref .Mutable inner` without unfolding `scalarResolved?`. -/
private theorem main_resolve_refMut
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {refMutP inner : PolyTyId} {r_in : ResolvedTy} {sz : Size} {al : Align}
    (hgp : getPolyTy? pc.bundle refMutP = .ok (.Ref .Mutable inner))
    (hres_in : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ.monoEnv inner false 63 false false = .ok r_in)
    (hpt_lay : r_in.pointee.layout = .Sized sz al) :
    ∃ r_ref : ResolvedTy,
      κ.resolvePoly? refMutP false 64 = .ok r_ref ∧
      r_ref.ty = .Ptr (.Ref .Mutable r_in.pointee) ∧
      r_ref.pointee = {
        layout := .Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64),
        inhabited := r_in.pointee.inhabited, unsafe_cells := .Sized [], freeze := true, unpin := true
      } := by
  have hres_po : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ.monoEnv inner true 63 false false = .ok r_in :=
    resolvePoly?_allowPo_mono_gen 63 κ.monoEnv inner false false false r_in hres_in
  have hpt_eq : r_in.pointee =
      { layout := .Sized sz al,
        inhabited := r_in.pointee.inhabited,
        unsafe_cells := r_in.pointee.unsafe_cells,
        freeze := r_in.pointee.freeze,
        unpin := r_in.pointee.unpin } := by
    cases h : r_in.pointee
    rw [h] at hpt_lay; dsimp at hpt_lay; subst hpt_lay; rfl
  have hsr :
      MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ.monoEnv refMutP false 64 = .ok
        { ty := .Ptr (.Ref .Mutable {
            layout := .Sized sz al,
            inhabited := r_in.pointee.inhabited,
            unsafe_cells := r_in.pointee.unsafe_cells,
            freeze := r_in.pointee.freeze,
            unpin := r_in.pointee.unpin }),
          pointee := {
            layout := .Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64),
            inhabited := r_in.pointee.inhabited, unsafe_cells := .Sized [], freeze := true, unpin := true
          },
          isCycleStub := r_in.isCycleStub,
          nominalKey := .ref .Mutable r_in.nominalKey } := by
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp]
    simp only [bind, Except.bind, Pure.pure, Except.pure, hres_po]
    rw [hpt_eq]
    rfl
  rw [← hpt_eq] at hsr
  exact ⟨_, hsr, rfl, rfl⟩

/-- Pure helper unpacking `mainPolyFun` block 3 (`StorageDead 13, 12, 11; _0 = (); Return`). -/
private theorem main_bb3_stmts_inst
    {pc : ProgCtx X86_64} {tbl : MonoTables} {monoEnv : MonoEnv} {mainFn : Function}
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl mainPolyFun monoEnv mainFn)
    {r_unit : ResolvedTy}
    (hres_unit : MiniRust.Poly.resolvePoly? X86_64 pc.bundle monoEnv unitId false 64 = .ok r_unit) :
    ∃ mTerm3 mKind3 ms0 ms1 ms2,
      mainFn.blocks.get ⟨mkName 3⟩ =
        some ⟨[ms0, ms1, ms2, .Assign (.Local ⟨mkName 0⟩) (.Tuple [] r_unit.ty)], mTerm3, mKind3⟩ ∧
      TermInst X86_64 pc.bundle pc.env.prog tbl monoEnv .Return mTerm3 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageDead 13) ms0 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageDead 12) ms1 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageDead 11) ms2 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.Assign (.Local 0) (.Tuple [] unitId))
        (.Assign (.Local ⟨mkName 0⟩) (.Tuple [] r_unit.ty)) := by
  let pbb3 : PolyBasicBlock := {
    statements := [
      .StorageDead 13,
      .StorageDead 12,
      .StorageDead 11,
      .Assign (.Local 0) (.Tuple [] unitId)
    ]
    terminator := .Return
    kind := .Regular
  }
  obtain ⟨mbb3, hmbb3_get, hbi3⟩ := hstd.blocks_ok 3 pbb3 (by simp [mainPolyFun, pbb3])
  rcases mbb3 with ⟨mStmts3, mTerm3, mKind3⟩
  rcases hbi3 with ⟨hstmts3, hterm3, _hkind3⟩
  have hstmts3' := StmtListInst.to_listRel_of_no_local_nonEntry_validate hstmts3 (by simp [pbb3])
  cases hstmts3' with
  | cons hst0 hrel1 =>
  cases hrel1 with
  | cons hst1 hrel2 =>
  cases hrel2 with
  | cons hst2 hrel3 =>
  cases hrel3 with
  | cons hst3 hrel4 =>
  cases hrel4 with
  | nil =>
  rename_i ms0 ms1 ms2 ms3
  have hst3_cp := hst3
  cases hst3 with | assign _ _ _ _ hdest3 hsrc3 =>
  cases hdest3 with | «local» =>
  cases hsrc3 with | tuple _ _ _ mTy3 hrt3 hvl3 =>
  cases hvl3 with | nil =>
  have hres_ty_unit : MiniRust.Poly.resolvePolyTy? X86_64 pc.bundle monoEnv unitId = .ok r_unit.ty := by
    unfold MiniRust.Poly.resolvePolyTy?
    have hr : MiniRust.Poly.resolvePoly? X86_64 pc.bundle monoEnv unitId false 64 = .ok r_unit := hres_unit
    simp only [hr, Functor.map, Except.map]
  have hmTy3 : mTy3 = r_unit.ty := by rw [hres_ty_unit] at hrt3; cases hrt3; rfl
  subst hmTy3
  exact ⟨mTerm3, mKind3, ms0, ms1, ms2, hmbb3_get, hterm3, hst0, hst1, hst2, hst3_cp⟩

/-- Verified Block 3 of `mainPolyFun`:
    `StorageDead 13`, `StorageDead 12`, `StorageDead 11`, `Assign (.Local 0) (.Tuple [] unitId)`, `Return`. -/
private theorem main_block3_wp
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc} {tbl : MonoTables}
    (hwide : Target.WidePtrWf X86_64)
    (hFuel : BundleFuelStable X86_64 pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ0 κ_opt : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (caller_fr fr3 : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
    (mainFn : Function)
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl mainPolyFun κ0.monoEnv mainFn)
    (hfr3_fn : fr3.func = mainFn)
    (hfr3_pop : fr3.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hfr3_blk : fr3.next_block = ⟨mkName 3⟩)
    (hfr3_stmt : fr3.next_stmt = 0)
    (locals0 : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hloc0_entries : locals0.entries = [(⟨mkName 0⟩, ret_ptr)])
    (id0 : AllocId) (sz0 : Size) (al0 : Align)
    (hret_prov : ret_ptr.provenance = some (id0, ()))
    (hret_pos : 0 < ret_ptr.addr) (hret_al : al0.isAligned ret_ptr.addr = true)
    (id11 id12 id13 : AllocId) (ba11 ba12 ba13 : Address)
    {r_unit r_u32 r_opt r_ref_opt : ResolvedTy}
    {sz_u32 sz_opt sz_ref : Size} {al_u32 al_opt al_ref : Align}
    (hres_unit : κ0.resolvePoly? unitId false 64 = .ok r_unit)
    (hunit_ty : r_unit.ty = MiniRust.unitTy)
    (hunit_lay : r_unit.ty.layout? X86_64 = some (.Sized sz0 al0))
    (hres_u32 : κ0.resolvePoly? u32Id false 64 = .ok r_u32)
    (hu32_lay : r_u32.ty.layout? X86_64 = some (.Sized sz_u32 al_u32))
    (hres_opt : κ0.resolvePoly? optU32Id false 64 = .ok r_opt)
    (hopt_lay : r_opt.ty.layout? X86_64 = some (.Sized sz_opt al_opt))
    (hres_ref_opt : κ0.resolvePoly? refMutOptU32Id false 64 = .ok r_ref_opt)
    (href_opt_lay : r_ref_opt.ty.layout? X86_64 = some (.Sized sz_ref al_ref))
    (hfr3_locs : fr3.locals =
      ((locals0.insertOnly ⟨mkName 11⟩ { addr := ba11, provenance := some (id11, ()) }).insertOnly
        ⟨mkName 12⟩ { addr := ba12, provenance := some (id12, ()) }).insertOnly
        ⟨mkName 13⟩ { addr := ba13, provenance := some (id13, ()) })
    (n : Int) (ℓ11 : Loan) (v_opt : LLBCVal)
    (hv_opt_no : v_opt.hasOuterLoan = false) (hv_opt_bot : v_opt.hasNoBot = true)
    (hv_opt_uc : v_opt.hasNoOuterUnsafeCell = true)
    (hres_opt_c : ∃ rc, κ_opt.resolvePoly? optTv0Id false 64 = .ok rc ∧ rc.ty = r_opt.ty ∧
      rc.pointee.layout.isSized = true ∧ (rc.pointee.freeze = true ∨ v_opt.hasNoOuterAdt = true)) :
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 ∗
    live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
    live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
    stackSlotTok X86_64 id13 .Stack ba13 sz_u32 al_u32 ∗
    live_place_pts X86_64 pc.env (stackPlace id13 ba13) (.own 1) (.Int n) r_u32.ty ∗
    stackSlotTok X86_64 id12 .Stack ba12 sz_ref al_ref ∗
    live_place_pts X86_64 pc.env (stackPlace id12 ba12) (.own 1) (.Ptr (stackPlace id11 ba11).ptr) r_ref_opt.ty ∗
    locOwn (GF := GF) γf (.alloc id11) optU32Id (.loanMut ℓ11) ∗
    alloc_info (T := X86_64) id11 .Stack ba11 sz_opt al_opt ∗
    (ℓ11 ↦mut[κ_opt, γt, optTv0Id] v_opt) ∗
    (∀ (ret_val : MrValue) (caller_th' : Thread (BasicMem X86_64)),
      ⌜({ stack := callers ++ [caller_fr], state := ThreadState.Enabled, unwind_payloads := up } :
          Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
      mainSpec.Post γt ret_val -∗
      NaPool γt F -∗
      live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val r_unit.ty -∗
      threadWP pc.env TermPost tid caller_th') ⊢@{IProp GF}
      LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr, fr3], state := .Enabled, unwind_payloads := up } := by
  rcases ret_ptr with ⟨ret_addr, ret_prov⟩
  dsimp only at hret_prov hret_pos hret_al hloc0_entries
  subst hret_prov
  let ret_ptr : ThinPointer (BasicProvenance Unit) := { addr := ret_addr, provenance := some (id0, ()) }
  obtain ⟨mTerm3, mKind3, ms0, ms1, ms2, hmbb3_get, hterm3, hst0, hst1, hst2, hst3'⟩ :=
    main_bb3_stmts_inst hstd hres_unit
  let ms3 : MiniRust.Statement := .Assign (.Local ⟨mkName 0⟩) (.Tuple [] r_unit.ty)
  let mbb3' : BasicBlock := ⟨[ms0, ms1, ms2, ms3], mTerm3, mKind3⟩
  have hfr3_bb : fr3.func.blocks.get fr3.next_block = some mbb3' := by
    rw [hfr3_fn, hfr3_blk]; exact hmbb3_get
  obtain ⟨r_0, hres_0, hmfn_0⟩ := hstd.locals_ok 0 unitId (by simp [mainPolyFun])
  have hr0_eq : r_0 = r_unit := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_0 := hres_0
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
    rw [h1] at h0; cases h0; rfl
  rw [hr0_eq] at hmfn_0
  obtain ⟨r_11, hres_11, hmfn_11⟩ := hstd.locals_ok 11 optU32Id (by simp [mainPolyFun])
  have hr11_eq : r_11 = r_opt := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv optU32Id false 64 = .ok r_11 := hres_11
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv optU32Id false 64 = .ok r_opt := hres_opt
    rw [h1] at h0; cases h0; rfl
  rw [hr11_eq] at hmfn_11
  obtain ⟨r_12, hres_12, hmfn_12⟩ := hstd.locals_ok 12 refMutOptU32Id (by simp [mainPolyFun])
  have hr12_eq : r_12 = r_ref_opt := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutOptU32Id false 64 = .ok r_12 := hres_12
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutOptU32Id false 64 = .ok r_ref_opt := hres_ref_opt
    rw [h1] at h0; cases h0; rfl
  rw [hr12_eq] at hmfn_12
  obtain ⟨r_13, hres_13, hmfn_13⟩ := hstd.locals_ok 13 u32Id (by simp [mainPolyFun])
  have hr13_eq : r_13 = r_u32 := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv u32Id false 64 = .ok r_13 := hres_13
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv u32Id false 64 = .ok r_u32 := hres_u32
    rw [h1] at h0; cases h0; rfl
  rw [hr13_eq] at hmfn_13
  -- Set up local-map removal identities for StorageDead 13, 12, 11
  let ptr11 : ThinPointer (BasicProvenance Unit) := { addr := ba11, provenance := some (id11, ()) }
  let ptr12 : ThinPointer (BasicProvenance Unit) := { addr := ba12, provenance := some (id12, ()) }
  let ptr13 : ThinPointer (BasicProvenance Unit) := { addr := ba13, provenance := some (id13, ()) }
  let locs11 := locals0.insertOnly ⟨mkName 11⟩ ptr11
  let locs12 := locs11.insertOnly ⟨mkName 12⟩ ptr12
  have hnot11 : ∀ p ∈ locals0.entries, p.1 ≠ ⟨mkName 11⟩ := by
    intro p hp; rw [hloc0_entries, List.mem_singleton] at hp; subst hp; simp [mkName]
  have hnot12 : ∀ p ∈ locs11.entries, p.1 ≠ ⟨mkName 12⟩ :=
    main_specMap_not_mem_insertOnly locals0 ⟨mkName 11⟩ ⟨mkName 12⟩ ptr11 (by simp [mkName])
      (fun p hp => by rw [hloc0_entries, List.mem_singleton] at hp; subst hp; simp [mkName])
  have hnot13 : ∀ p ∈ locs12.entries, p.1 ≠ ⟨mkName 13⟩ :=
    main_specMap_not_mem_insertOnly locs11 ⟨mkName 12⟩ ⟨mkName 13⟩ ptr12 (by simp [mkName])
      (main_specMap_not_mem_insertOnly locals0 ⟨mkName 11⟩ ⟨mkName 13⟩ ptr11 (by simp [mkName])
        (fun p hp => by rw [hloc0_entries, List.mem_singleton] at hp; subst hp; simp [mkName]))
  have hrem13 : fr3.locals.remove ⟨mkName 13⟩ = (some ptr13, locs12) := by
    rw [hfr3_locs]; exact main_specMap_remove_insertOnly_of_not_mem locs12 ⟨mkName 13⟩ ptr13 hnot13
  have hrem12 : locs12.remove ⟨mkName 12⟩ = (some ptr12, locs11) :=
    main_specMap_remove_insertOnly_of_not_mem locs11 ⟨mkName 12⟩ ptr12 hnot12
  have hrem11 : locs11.remove ⟨mkName 11⟩ = (some ptr11, locals0) :=
    main_specMap_remove_insertOnly_of_not_mem locals0 ⟨mkName 11⟩ ptr11 hnot11
  have hloc0_get : locals0.get ⟨mkName 0⟩ = some ret_ptr := by
    unfold SpecMap.get; rw [hloc0_entries]; simp; rfl
  let fr3_end : StackFrame (BasicMem X86_64) :=
    { fr3 with locals := locals0, next_stmt := fr3.next_stmt + 1 + 1 + 1 + 1 }
  let TermCont : Thread (BasicMem X86_64) → IProp GF := fun th =>
    iprop(⌜th = { stack := callers ++ [caller_fr, fr3_end], state := .Enabled, unwind_payloads := up }⌝ ∗
      stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 ∗
      live_place_pts X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Tuple []) r_unit.ty ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
      (∀ (ret_val : MrValue) (caller_th' : Thread (BasicMem X86_64)),
        ⌜({ stack := callers ++ [caller_fr], state := ThreadState.Enabled, unwind_payloads := up } :
            Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        mainSpec.Post γt ret_val -∗
        NaPool γt F -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val r_unit.ty -∗
        threadWP pc.env TermPost tid caller_th'))
  iintro ⟨Htok0, Hpts0_u, Hcaller_u, Htok13, Hpts13, Htok12, Hpts12, Hfrag11, #Hinfo11, Hmut11, Hpost_ret⟩
  -- Unpack local 11 borrow before stepping through statements
  ihave Hup := main_lupd_unpack_loanMut hFuel hSemWf κ0 κ_opt γt γf id11 ba11 optU32Id optTv0Id ℓ11 v_opt
    hres_opt hopt_lay hres_opt_c hv_opt_no hv_opt_bot hv_opt_uc $$ [Hfrag11 Hmut11]
  · isplitr; · iexact Hinfo11
    iframe Hfrag11 Hmut11
  iapply (LCfgWP_lupd κ0 γt γf TermPost tid) $$ [Hup]
  · iexact Hup
  iintro ⟨Htok11, %mv11, Hpts11⟩
  have hret_term : ∀ callers' fr' up',
      fr'.func.blocks.get fr'.next_block = some mbb3' →
      (fr'.next_stmt == mbb3'.statements.len) = true →
      TermCont { stack := callers' ++ [fr'], state := .Enabled, unwind_payloads := up' } ⊢@{IProp GF}
        LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := callers' ++ [fr'], state := .Enabled, unwind_payloads := up' } := by
    intro callers' fr' up' hbb' hlen'
    iintro ⟨%hth_eq, Htok0', Hpts0', Hcaller_u', Hpost_ret'⟩
    have hstk_eq := congrArg Thread.stack hth_eq
    have hst_eq := congrArg Thread.state hth_eq
    have hup_eq := congrArg Thread.unwind_payloads hth_eq
    dsimp only at hstk_eq hst_eq hup_eq
    have hcons : callers' = callers ++ [caller_fr] ∧ fr' = fr3_end := by
      have hrev := congrArg List.reverse hstk_eq
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at hrev
      injection hrev with h1 h2
      have hcallers : callers' = callers ++ [caller_fr] := by
        simpa [List.reverse_append] using congrArg List.reverse h2
      exact ⟨hcallers, h1⟩
    rcases hcons with ⟨rfl, rfl⟩
    have hno_unit : r_unit.ty.hasNoSafePtrs = true := by
      rw [hunit_ty]; simp [MiniRust.unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
    have hwf_unit : r_unit.ty.Wf X86_64 pc.env.prog := κ0.resolvePoly?_ty_wf hres_unit
    have hDeref : (emp : IProp GF) ⊢@{IProp GF}
        WPi embedLangStep tid (ExceptT.run (pc.env.checkValueDerefLang (.Tuple []) r_unit.ty)) @>
          langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun _ => emp }} := by
      iintro _
      iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid
        (Ms := ⊤) pc.env (.Tuple []) r_unit.ty hno_unit)
      rw [hunit_ty]; iapply swap_val_valid_unit; itrivial
    have hfr3_end_bb : fr3_end.func.blocks.get fr3_end.next_block = some mbb3' := by
      simpa [fr3_end, mbb3'] using hfr3_bb
    have hfr3_end_ret : fr3_end.func.locals.get fr3_end.func.ret = some r_unit.ty := by
      simpa [fr3_end, hfr3_fn, hstd.ret_eq, mainPolyFun] using hmfn_0
    have hfr3_end_loc : fr3_end.locals.get fr3_end.func.ret = some ret_ptr := by
      dsimp only [fr3_end]; rw [hfr3_fn, hstd.ret_eq]; dsimp only [mainPolyFun]
      exact hloc0_get
    have hfr3_end_entries : fr3_end.locals.entries = [] ++ (fr3_end.func.ret, ret_ptr) :: [] := by
      dsimp only [fr3_end]; rw [hfr3_fn, hstd.ret_eq]; dsimp only [mainPolyFun]
      exact hloc0_entries
    rw [show callers ++ [caller_fr] ++ [fr3_end] = callers ++ [caller_fr, fr3_end] from by
      simp [List.append_assoc]]
    iapply (lcfg_termInst_return_live hwide κ0 γt γf TermPost tid (fun _ _ => iprop(False))
      caller_fr fr3_end callers up' mbb3' tbl mTerm3 nb ub caller_ret_ptr ret_ptr r_unit.ty
      (.Tuple []) [] [] emp hfr3_end_bb hlen' hterm3 rfl hfr3_pop hfr3_end_ret hfr3_end_loc
      hfr3_end_entries hwf_unit hDeref)
    isplitr; · itrivial
    isplitl [Htok0']
    · iexists id0, sz0, al0
      isplitr; · ipureintro; exact ⟨rfl, hunit_lay⟩
      iexact Htok0'
    isplitl [Hpts0']; · iexact Hpts0'
    isplitr; · simp [listSep]; itrivial
    isplitl [Hcaller_u']; · iexact Hcaller_u'
    iintro _ Hpool' Hcaller_pts
    rw [hup_eq]
    ihave Hfin := Hpost_ret' $$ %(.Tuple []) %{ stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
    iapply Hfin $$ [] [] Hpool' Hcaller_pts
    · ipureintro; exact Thread.jumpToBlock_append_singleton ..
    · unfold mainSpec; ipureintro; rfl
  rw [show callers ++ [caller_fr, fr3] = (callers ++ [caller_fr]) ++ [fr3] from by simp [List.append_assoc]]
  iapply (lcfg_polyStmtsWP_sound κ0 γt γf TermPost tid _ tbl mbb3' TermCont hret_term
    (.cons hst0 (.cons hst1 (.cons hst2 (.cons hst3' .nil))))
    [] (callers ++ [caller_fr]) fr3 up rfl hfr3_bb hfr3_stmt)
  -- Step 3.0: StorageDead 13
  iapply (main_polyStmtsWP_storageDead_live κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr3 up
    13 r_u32.ty ptr13 locs12 id13 (.Int n) hst0
    (by rw [hfr3_fn]; exact hmfn_13) hu32_lay hrem13 rfl) $$ Htok13 [Hpts13]
  · dsimp only [ptr13, stackPlace]; iexact Hpts13
  -- Step 3.1: StorageDead 12
  let fr3_1 : StackFrame (BasicMem X86_64) := { fr3 with locals := locs12, next_stmt := fr3.next_stmt + 1 }
  iapply (main_polyStmtsWP_storageDead_live κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr3_1 up
    12 r_ref_opt.ty ptr12 locs11 id12 (.Ptr (stackPlace id11 ba11).ptr) hst1
    (by simpa [fr3_1, hfr3_fn] using hmfn_12) href_opt_lay hrem12 rfl) $$ Htok12 [Hpts12]
  · dsimp only [ptr12, stackPlace]; iexact Hpts12
  -- Step 3.2: StorageDead 11
  let fr3_2 : StackFrame (BasicMem X86_64) := { fr3_1 with locals := locs11, next_stmt := fr3_1.next_stmt + 1 }
  iapply (main_polyStmtsWP_storageDead_live κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr3_2 up
    11 r_opt.ty ptr11 locals0 id11 mv11 hst2
    (by simpa [fr3_2, fr3_1, hfr3_fn] using hmfn_11) hopt_lay hrem11 rfl) $$ Htok11 [Hpts11]
  · dsimp only [ptr11, stackPlace]; iexact Hpts11
  -- Step 3.3: Assign (.Local 0) (.Tuple [] unitId)
  let fr3_3 : StackFrame (BasicMem X86_64) := { fr3_2 with locals := locals0, next_stmt := fr3_2.next_stmt + 1 }
  have hpts0_u_sp : live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ⊢@{IProp GF}
      live_place_pts_uninit X86_64 pc.env (stackPlace id0 ret_addr) (.own 1) r_unit.ty := by
    iintro H; dsimp only [stackPlace]; iexact H
  ihave Hpts0_u' := hpts0_u_sp $$ Hpts0_u
  iapply (main_polyStmtsWP_assign_unit_local hwide κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr3_3 up
    0 id0 ret_addr hst3' hres_unit hunit_ty
    (by simpa [fr3_3, fr3_2, fr3_1, hfr3_fn] using hmfn_0) hloc0_get) $$ Htok0 Hpts0_u'
  · iintro Htok0'' Hpts0''
    unfold PolyStmtsWP
    isplitr; · ipureintro; simp [fr3_end, fr3_3, fr3_2, fr3_1, List.append_assoc]
    dsimp only [stackPlace]
    iframe Htok0'' Hpts0'' Hcaller_u Hpost_ret

/-- Pure helper unpacking `ValueInst` for `.Constant (.Int n scU32Int) u32Id`. -/
private theorem main_valueInst_const_u32
    {pc : ProgCtx X86_64} {tbl : MonoTables} {monoEnv : MonoEnv}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    {n : Int} {mVal : ValueExpr}
    (hv : ValueInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.Constant (.Int n scU32Int) u32Id) mVal) :
    mVal = .Constant (.Int n) scU32Ty := by
  have hres_ty : MiniRust.Poly.resolvePolyTy? X86_64 pc.bundle monoEnv u32Id = .ok scU32Ty := by
    unfold MiniRust.Poly.resolvePolyTy? MiniRust.Poly.resolvePoly?
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  cases hv with
  | constantEnumInt _ _ _ _ _ _ _ _ _ h1 => rw [hres_ty] at h1; cases h1
  | constantUnitInt _ _ _ _ _ h1 => rw [hres_ty] at h1; cases h1
  | constant _ _ mTy mv h1 _ hc =>
    rw [hres_ty] at h1; injection h1 with hty; subst hty
    dsimp [scU32Ty] at hc
    cases hc with
    | intPlain => rfl

/-- Pure helper unpacking `ValueInst` for `MyOption<u32>::Some(42)`. -/
private theorem main_valueInst_optU32_some42
    {pc : ProgCtx X86_64} {tbl : MonoTables} {monoEnv : MonoEnv}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    {r_opt : ResolvedTy}
    (hres_opt : MiniRust.Poly.resolvePoly? X86_64 pc.bundle monoEnv optU32Id false 64 = .ok r_opt)
    {mSrc : ValueExpr}
    (hv : ValueInst X86_64 pc.bundle pc.env.prog tbl monoEnv
      (.Variant optDeclId 1 (.Tuple [.Constant (.Int 42 scU32Int) u32Id] u32Id) optU32Id) mSrc) :
    ∃ varTy : MiniRust.Ty,
      mSrc = .Variant 1 (.Tuple [.Constant (.Int 42) scU32Ty] varTy) r_opt.ty := by
  cases hv with
  | variantOther _ _ _ _ _ _ _ hne => exact absurd rfl (hne [.Constant (.Int 42 scU32Int) u32Id] u32Id)
  | variantTuple _ _ _ _ _ mEnumTy variantTy disc mElems hres_en hdisc _ hvl =>
    have hres_opt_ty : MiniRust.Poly.resolvePolyTy? X86_64 pc.bundle monoEnv optU32Id = .ok r_opt.ty := by
      unfold MiniRust.Poly.resolvePolyTy?
      have hr : MiniRust.Poly.resolvePoly? X86_64 pc.bundle monoEnv optU32Id false 64 = .ok r_opt := hres_opt
      simp only [hr, Functor.map, Except.map]
    rw [hres_opt_ty] at hres_en; injection hres_en with hme; subst hme
    have hvd : variantDiscriminant? pc.bundle optDeclId 1 = .ok 1 := by
      unfold variantDiscriminant?
      rw [findAdt?_eq_of_eq hadts]; rfl
    rw [hvd] at hdisc; injection hdisc with hdc; subst hdc
    rcases hvl with _ | ⟨_, _, _, _, hv42, hvl⟩
    cases hvl
    have hm42 := main_valueInst_const_u32 hpoly hv42
    subst hm42
    exact ⟨variantTy, rfl⟩

/-- Generic `LValWP` step for `MyOption<u32>` `Some(42)` aggregate. -/
private theorem main_lval_variant_optU32
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ0 : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (th0 : Thread (BasicMem X86_64)) (varTy optTy : MiniRust.Ty) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th0
        (.Variant 1 (.Tuple [.Constant (.Int 42) scU32Ty] varTy) optTy)
        (fun mv mty => iprop(⌜mv = .Variant 1 (.Tuple [.Int 42]) ∧ mty = optTy⌝)) := by
  refine lval_variant κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th0 1 _ optTy _ _ ?_
  refine lval_tuple κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th0 [.Constant (.Int 42) scU32Ty] varTy _ _ ?_
  refine LValListWP_cons κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₂ := F) th0
    (.Constant (.Int 42) scU32Ty) [] _ emp ?_
  iintro _
  ihave Hc := lval_const_int κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th0 42 scU32Ty $$ []
  · itrivial
  iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hc
  iintro %mv0 %mty0 ⟨%hmv0, _⟩
  subst hmv0
  ihave Hnil := LValListWP_nil κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th0 $$ []
  · itrivial
  iapply (LValListWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hnil
  iintro %mvs %hmvs; subst hmvs
  ipureintro; exact ⟨rfl, rfl⟩

/-- Pure helper unpacking `TermInst` for `.Call (.Fun { funId, typeArgs := [pty], ... })`. -/
private theorem main_termInst_call_oneArgFun
    {pc : ProgCtx X86_64} {tbl : MonoTables} {monoEnv : MonoEnv}
    {funId : Nat} {pty : PolyTyId} {rty : ResolvedTy}
    {cc : CallingConvention} {args : List PolyArgumentExpr} {ret : PolyPlaceExpr} {nb : Nat}
    {mTerm : Terminator}
    (hres : MiniRust.Poly.resolvePoly? X86_64 pc.bundle monoEnv pty false 64 = .ok rty)
    (hnot_addr : ∀ p ptrTy, args ≠ [.ByValue (.AddrOf p ptrTy)])
    (ht : TermInst X86_64 pc.bundle pc.env.prog tbl monoEnv
      (.Call (.Fun { funId, typeArgs := [pty], constArgs := [], traitRefs := [] }) cc args ret (some nb) none)
      mTerm) :
    ∃ fnName fn mArgs mRet,
      mTerm = .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) cc mArgs mRet (some ⟨mkName nb⟩) none ∧
      tbl.fnOfKey { funId, env := { tyArgs := [rty], constArgs := [], traitArgs := [] } } = some fnName ∧
      pc.env.prog.functions.get fnName = some fn ∧
      ListRel (ArgInst X86_64 pc.bundle pc.env.prog tbl monoEnv) args mArgs ∧
      PlaceInst X86_64 pc.bundle pc.env.prog tbl monoEnv ret mRet := by
  have hres_po : MiniRust.Poly.resolvePoly? X86_64 pc.bundle monoEnv pty true 64 = .ok rty :=
    resolvePoly?_allowPo_mono 64 monoEnv pty false rty hres
  have hrc_eq : resolveCalleeFull? X86_64 pc.bundle monoEnv
      (.Fun { funId, typeArgs := [pty], constArgs := [], traitRefs := [] }) =
      .ok (.mono { funId, env := { tyArgs := [rty], constArgs := [], traitArgs := [] } }) := by
    unfold resolveCalleeFull? MiniRust.Poly.resolveTraitRefsWithParents?
    simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, Pure.pure, Except.pure, hres_po]
    rfl
  cases ht with
  | callNoopDestruct _ _ _ _ _ _ _ hci =>
    cases hci with
    | noopDestruct hrc => rw [hrc_eq] at hrc; cases hrc
  | callElidedDestructGoto _ _ _ _ _ _ hex =>
    rcases hex with ⟨p, ptrTy, _, hp, _⟩
    exact absurd hp (hnot_addr p ptrTy)
  | callDynByVal =>
    rename_i hrc _ _
    rw [hrc_eq] at hrc; cases hrc
  | call _ _ _ _ _ _ fnName mArgs mRet hci hargs hret =>
    cases hci with
    | mono key _ fn hrc hkey hfn =>
      simp only [hrc_eq, Except.ok.injEq, ResolvedCallee.mono.injEq] at hrc
      subst hrc
      exact ⟨fnName, fn, mArgs, mRet, rfl, hkey, hfn, hargs, hret⟩
    | _ => simp_all

/-- Pure helper unpacking `mainPolyFun` block 2 (`StorageDead 10..6`, `StorageLive 11`,
    `Assign 11 Some(42)`, `StorageLive 12`, `Assign 12 (&mut 11)`, `StorageLive 13`,
    `Call match_option<u32>`). -/
private theorem main_bb2_stmts_inst
    {pc : ProgCtx X86_64} {tbl : MonoTables} {monoEnv : MonoEnv} {mainFn : Function}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl mainPolyFun monoEnv mainFn)
    {r_opt r_u32 : ResolvedTy}
    (hres_opt : MiniRust.Poly.resolvePoly? X86_64 pc.bundle monoEnv optU32Id false 64 = .ok r_opt)
    (hres_u32 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle monoEnv u32Id false 64 = .ok r_u32) :
    ∃ (ms0 ms1 ms2 ms3 ms4 ms5 ms6 ms7 ms8 ms9 : MiniRust.Statement)
      (varTy : MiniRust.Ty) (fnName_opt : FnName) (fn_opt : Function) (mKind2 : BbKind),
      let mArg := ArgumentExpr.ByValue (.Load (.Local ⟨mkName 12⟩))
      let mRet := PlaceExpr.Local ⟨mkName 13⟩
      let mTerm2 := Terminator.Call (.Constant (.FnPointer fnName_opt) (.Ptr .FnPtr)) .Rust
        [mArg] mRet (some ⟨mkName 3⟩) none
      mainFn.blocks.get ⟨mkName 2⟩ = some ⟨[ms0, ms1, ms2, ms3, ms4, ms5, ms6, ms7, ms8, ms9], mTerm2, mKind2⟩ ∧
      ms6 = .Assign (.Local ⟨mkName 11⟩) (.Variant 1 (.Tuple [.Constant (.Int 42) scU32Ty] varTy) r_opt.ty) ∧
      tbl.fnOfKey { funId := matchOptFunId, env := { tyArgs := [r_u32], constArgs := [], traitArgs := [] } } = some fnName_opt ∧
      pc.env.prog.functions.get fnName_opt = some fn_opt ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageDead 10) ms0 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageDead 9) ms1 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageDead 8) ms2 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageDead 7) ms3 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageDead 6) ms4 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageLive 11) ms5 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv
        (.Assign (.Local 11) (.Variant optDeclId 1 (.Tuple [.Constant (.Int 42 scU32Int) u32Id] u32Id) optU32Id)) ms6 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageLive 12) ms7 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.Assign (.Local 12) (.AddrOf (.Local 11) refMutOptU32Id)) ms8 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageLive 13) ms9 ∧
      TermInst X86_64 pc.bundle pc.env.prog tbl monoEnv
        (.Call (.Fun { funId := matchOptFunId, typeArgs := [u32Id], constArgs := [], traitRefs := [] })
          .Rust [.ByValue (.Load (.Local 12))] (.Local 13) (some 3) none) mTerm2 := by
  let pbb2 : PolyBasicBlock := {
    statements := [
      .StorageDead 10, .StorageDead 9, .StorageDead 8, .StorageDead 7, .StorageDead 6,
      .StorageLive 11,
      .Assign (.Local 11) (.Variant optDeclId 1 (.Tuple [.Constant (.Int 42 scU32Int) u32Id] u32Id) optU32Id),
      .StorageLive 12,
      .Assign (.Local 12) (.AddrOf (.Local 11) refMutOptU32Id),
      .StorageLive 13
    ]
    terminator := .Call (.Fun { funId := matchOptFunId, typeArgs := [u32Id], constArgs := [], traitRefs := [] })
      .Rust [.ByValue (.Load (.Local 12))] (.Local 13) (some 3) none
    kind := .Regular
  }
  obtain ⟨mbb2, hmbb2_get, hbi2⟩ := hstd.blocks_ok 2 pbb2 (by simp [mainPolyFun, pbb2])
  rcases mbb2 with ⟨mStmts2, mTerm2, mKind2⟩
  rcases hbi2 with ⟨hstmts2, hterm2, _hkind2⟩
  have hstmts2' := StmtListInst.to_listRel_of_no_local_nonEntry_validate hstmts2 (by simp [pbb2])
  rcases hstmts2' with _ | ⟨hst0, hstmts2'⟩; rcases hstmts2' with _ | ⟨hst1, hstmts2'⟩
  rcases hstmts2' with _ | ⟨hst2, hstmts2'⟩; rcases hstmts2' with _ | ⟨hst3, hstmts2'⟩
  rcases hstmts2' with _ | ⟨hst4, hstmts2'⟩; rcases hstmts2' with _ | ⟨hst5, hstmts2'⟩
  rcases hstmts2' with _ | ⟨hst6, hstmts2'⟩; rcases hstmts2' with _ | ⟨hst7, hstmts2'⟩
  rcases hstmts2' with _ | ⟨hst8, hstmts2'⟩; rcases hstmts2' with _ | ⟨hst9, hstmts2'⟩
  cases hstmts2'
  rename_i ms0 ms1 ms2 ms3 ms4 ms5 ms6 ms7 ms8 ms9
  have hst6_cp := hst6
  cases hst6 with | assign _ _ _ _ hd6 hs6 =>
  cases hd6 with | «local» =>
  obtain ⟨variantTy, hms6_eq⟩ := main_valueInst_optU32_some42 hpoly hadts hres_opt hs6
  subst hms6_eq
  have hterm2_cp := hterm2
  obtain ⟨fnName_opt, fn_opt, mArgs, mRet, hmTerm2, hkey_opt, hfn_opt, hargs, hret⟩ :=
    main_termInst_call_oneArgFun hres_u32 (fun _ _ h => by cases h) hterm2
  subst hmTerm2
  rcases hargs with _ | ⟨ha0, hargs⟩
  cases hargs
  cases ha0 with | byValue _ _ hv0 =>
  cases hv0 with | load _ _ hp0 =>
  cases hp0 with | «local» =>
  cases hret with | «local» =>
  exact ⟨ms0, ms1, ms2, ms3, ms4, ms5, _, ms7, ms8, ms9, variantTy, fnName_opt, fn_opt, mKind2,
    hmbb2_get, rfl, hkey_opt, hfn_opt, hst0, hst1, hst2, hst3, hst4, hst5, hst6_cp, hst7, hst8, hst9, hterm2_cp⟩

private theorem entails_of_later_entails {GF : BundledGFunctors} {P Q : IProp GF}
    (h : iprop(▷ P) ⊢@{IProp GF} Q) : P ⊢@{IProp GF} Q := by
  iintro H; iapply h; inext; iexact H

/-- 1-argument specialization of `LArgListWP_cons` + `LArgListWP_nil` with zero mvars. -/
private theorem main_largList_one
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ0 : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (arg : ArgumentExpr)
    (Φ : SpecList (MrValue × MiniRust.Ty) → IProp GF) :
    LArgWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arg
      (fun mv mty => Φ [(mv, mty)]) ⊢@{IProp GF}
      LArgListWP κ0 γt γf (threadWP pc.env TermPost) tid F F self [arg] Φ := by
  refine LArgListWP_cons κ0 γt γf (threadWP pc.env TermPost) tid (F₂ := F) self arg [] Φ _ ?_
  iintro H1
  iapply (LArgWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] H1
  iintro %mv %mty HΦ
  ihave Hnil := LArgListWP_nil κ0 γt γf (threadWP pc.env TermPost) tid self $$ []
  · itrivial
  iapply (LArgListWP_wand κ0 γt γf (threadWP pc.env TermPost) tid) $$ [HΦ] Hnil
  iintro %mvs %hmvs; subst hmvs; iexact HΦ

/-- 2-argument specialization of `LArgListWP_cons` + `LArgListWP_nil` with zero mvars. -/
private theorem main_largList_two
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ0 : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem X86_64)) (arg1 arg2 : ArgumentExpr)
    (Φ : SpecList (MrValue × MiniRust.Ty) → IProp GF) :
    LArgWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arg1
      (fun mv1 ty1 =>
        LArgWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arg2
          (fun mv2 ty2 => Φ [(mv1, ty1), (mv2, ty2)])) ⊢@{IProp GF}
      LArgListWP κ0 γt γf (threadWP pc.env TermPost) tid F F self [arg1, arg2] Φ := by
  refine LArgListWP_cons κ0 γt γf (threadWP pc.env TermPost) tid (F₂ := F) self arg1 [arg2] Φ _ ?_
  iintro H1
  iapply (LArgWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] H1
  iintro %mv1 %ty1 H2
  iapply (main_largList_one κ0 γt γf TermPost tid self arg2 (fun mvs => Φ ((mv1, ty1) :: mvs))) $$ H2

/-- Terminator WP helper for Block 2: call `match_option<u32>(&mut 11)` into `13` and jump to Block 3 (`main_block3_wp`). -/
private theorem main_bb2_call_wp
    {pc : ProgCtx X86_64} {tbl : MonoTables}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (hwide : Target.WidePtrWf X86_64)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hInit : pc.env.prog.InitOk X86_64 = true)
    (κ0 : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF)))
    (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (caller_fr fr2_end : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
    (mainFn : Function)
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl mainPolyFun κ0.monoEnv mainFn)
    (harg_nil : κ0.tyArgs = []) (hc_nil : κ0.constArgs = []) (htr_nil : κ0.traitArgs = [])
    (hinst_swap : ∀ (κ : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF))) (fnName : FnName) (func : Function),
      EnvDynKeysNorm κ.monoEnv →
      tbl.fnOfKey { funId := swapFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl swapPolyFun κ.monoEnv func)
    (hinst_opt : ∀ (κ : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF))) (fnName : FnName) (func : Function),
      EnvDynKeysNorm κ.monoEnv →
      tbl.fnOfKey { funId := matchOptFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl matchOptPolyFun κ.monoEnv func)
    (hfr2_fn : fr2_end.func = mainFn)
    (hfr2_pop : fr2_end.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (locals0 : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hloc0_entries : locals0.entries = [(⟨mkName 0⟩, ret_ptr)])
    (id0 : AllocId) (sz0 : Size) (al0 : Align)
    (hret_prov : ret_ptr.provenance = some (id0, ()))
    (hret_pos : 0 < ret_ptr.addr) (hret_al : al0.isAligned ret_ptr.addr = true)
    (id11 id12 id13 : AllocId) (ba11 ba12 ba13 : Address) (ℓ11 : Loan)
    {r_unit r_u32 r_opt r_ref_opt : ResolvedTy}
    {sz_opt : Size} {al_opt : Align}
    (hres_unit : κ0.resolvePoly? unitId false 64 = .ok r_unit)
    (hunit_ty : r_unit.ty = MiniRust.unitTy)
    (hunit_lay : r_unit.ty.layout? X86_64 = some (.Sized sz0 al0))
    (hres_u32 : κ0.resolvePoly? u32Id false 64 = .ok r_u32)
    (hu32_ty : r_u32.ty = scU32Ty)
    (hres_opt : κ0.resolvePoly? optU32Id false 64 = .ok r_opt)
    (hopt_wf : r_opt.ty.Wf X86_64 pc.env.prog)
    (hopt_lay : r_opt.ty.layout? X86_64 = some (.Sized sz_opt al_opt))
    (hopt_pt : r_opt.pointee.layout = .Sized sz_opt al_opt)
    (hopt_inh : r_opt.pointee.inhabited = true)
    (hopt_sz_inb : SpecInt.inBounds sz_opt.bytes .Signed (Target.ptrSize X86_64) = true)
    (hres_ref_opt : κ0.resolvePoly? refMutOptU32Id false 64 = .ok r_ref_opt)
    (hopt_ref_eq : r_ref_opt.ty = .Ptr (.Ref .Mutable r_opt.pointee))
    (href_opt_lay : r_ref_opt.ty.layout? X86_64 =
      some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)))
    (hwf_ref_opt : r_ref_opt.ty.Wf X86_64 pc.env.prog)
    (hpos11 : 0 < ba11) (hal11 : al_opt.isAligned ba11 = true)
    (hend11 : SpecInt.inBounds (ba11 + sz_opt.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (hfr2_locs : fr2_end.locals =
      ((locals0.insertOnly ⟨mkName 11⟩ { addr := ba11, provenance := some (id11, ()) }).insertOnly
        ⟨mkName 12⟩ { addr := ba12, provenance := some (id12, ()) }).insertOnly
        ⟨mkName 13⟩ { addr := ba13, provenance := some (id13, ()) })
    (mbb2 : BasicBlock) (fnName_opt : FnName) (fn_opt : Function) (fnPtr_opt : MrThinPtr)
    (hbb2 : fr2_end.func.blocks.get fr2_end.next_block = some mbb2)
    (hlen2 : (fr2_end.next_stmt == mbb2.statements.len) = true)
    (hterm2 : TermInst X86_64 pc.bundle pc.env.prog tbl κ0.monoEnv
      (.Call (.Fun { funId := matchOptFunId, typeArgs := [u32Id], constArgs := [], traitRefs := [] })
        .Rust [.ByValue (.Load (.Local 12))] (.Local 13) (some 3) none) mbb2.terminator)
    (hm_term2 : mbb2.terminator = .Call (.Constant (.FnPointer fnName_opt) (.Ptr .FnPtr)) .Rust
      [.ByValue (.Load (.Local ⟨mkName 12⟩))] (.Local ⟨mkName 13⟩) (some ⟨mkName 3⟩) none)
    (hkey_opt : tbl.fnOfKey { funId := matchOptFunId, env := { tyArgs := [r_u32], constArgs := [], traitArgs := [] } } =
      some fnName_opt)
    (hfn_opt : pc.env.prog.functions.get fnName_opt = some fn_opt)
    (hfnptr_opt : FnPtrDomValid pc.env fnName_opt fnPtr_opt) :
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 ∗
    live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
    live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
    stackSlotTok X86_64 id13 .Stack ba13 scU32Int.size ((Align.fromBytesConst 4).get (by decide)) ∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id13 ba13) (.own 1) r_u32.ty ∗
    stackSlotTok X86_64 id12 .Stack ba12 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
    live_place_pts X86_64 pc.env (stackPlace id12 ba12) (.own 1) (.Ptr (stackPlace id11 ba11).ptr) r_ref_opt.ty ∗
    locOwn (GF := GF) γf (.alloc id11) optU32Id (.loanMut ℓ11) ∗
    alloc_info (T := X86_64) id11 .Stack ba11 sz_opt al_opt ∗
    (ℓ11 ↦addr stackPlace id11 ba11) ∗
    (ℓ11 ↦mut[κ0, γt, optU32Id] (.variant 1 [.int 42])) ∗
    live_place_inbounds X86_64 (stackPlace id11 ba11) sz_opt ∗
    (∀ (ret_val : MrValue) (caller_th' : Thread (BasicMem X86_64)),
      ⌜({ stack := callers ++ [caller_fr], state := ThreadState.Enabled, unwind_payloads := up } :
          Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
      mainSpec.Post γt ret_val -∗
      NaPool γt F -∗
      live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val r_unit.ty -∗
      threadWP pc.env TermPost tid caller_th') ⊢@{IProp GF}
      LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [fr2_end], state := .Enabled, unwind_payloads := up } := by
  have _ := hopt_wf
  obtain ⟨_, _, hmfn_12⟩ := hstd.locals_ok 12 refMutOptU32Id (by simp [mainPolyFun])
  obtain ⟨r_12, hres_12, hmfn_12'⟩ := hstd.locals_ok 12 refMutOptU32Id (by simp [mainPolyFun])
  have hr12_eq : r_12 = r_ref_opt := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutOptU32Id false 64 = .ok r_12 := hres_12
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutOptU32Id false 64 = .ok r_ref_opt := hres_ref_opt
    rw [h1] at h0; cases h0; rfl
  rw [hr12_eq] at hmfn_12'
  obtain ⟨r_13, hres_13, hmfn_13⟩ := hstd.locals_ok 13 u32Id (by simp [mainPolyFun])
  have hr13_eq : r_13 = r_u32 := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv u32Id false 64 = .ok r_13 := hres_13
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv u32Id false 64 = .ok r_u32 := hres_u32
    rw [h1] at h0; cases h0; rfl
  rw [hr13_eq] at hmfn_13
  have hu32_lay : r_u32.ty.layout? X86_64 = some (.Sized scU32Int.size ((Align.fromBytesConst 4).get (by decide))) := by
    rw [hu32_ty]; rfl
  let OptG : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF)) → LLBCThreadId → Loan → LLBCVal → IProp GF :=
    fun _ _ ℓ v_opt => iprop(⌜ℓ = ℓ11 ∧ v_opt = .variant 1 [.int 42]⌝)
  obtain ⟨I, hI, hspec_opt⟩ := main_inst_matchOpt_u32 TermPost (fun _ _ _ _ _ _ => iprop(emp)) OptG tbl
    hpoly hadts hwide hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
    κ0 harg_nil htr_nil r_u32 hres_u32 fnName_opt fn_opt hkey_opt hfn_opt hinst_swap hinst_opt
  let κ_opt := buildCalleeInstCtx hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
    κ0 [u32Id] [r_u32] (by rw [List.mapM_cons, List.mapM_nil, hres_u32]; rfl)
    (fun pty hp => by simp only [List.mem_singleton] at hp; subst hp; exact u32Id_shareable hpoly κ0) [] []
  have hmono_opt : κ_opt.monoEnv = { tyArgs := [r_u32], constArgs := [], traitArgs := [] } := by
    simpa [κ_opt] using buildCalleeInstCtx_monoEnv hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty
      SemCtxShareWf.empty κ0 [u32Id] [r_u32] (by rw [List.mapM_cons, List.mapM_nil, hres_u32]; rfl)
      (fun pty hp => by simp only [List.mem_singleton] at hp; subst hp; exact u32Id_shareable hpoly κ0) [] []
  have hres_opt_c : κ_opt.resolvePoly? optTv0Id false 64 = .ok r_opt :=
    main_resolve_opt_eq hpoly hadts κ0 κ_opt r_u32 r_opt hres_u32 hmono_opt hres_opt
  have hgp_ref_opt_c : getPolyTy? pc.bundle refMutOptTv0Id = .ok (.Ref .Mutable optTv0Id) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hres_opt_c63 : ∃ r_opt63,
      MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_opt.monoEnv optTv0Id false 63 false false = .ok r_opt63 ∧
      r_opt63.pointee = r_opt.pointee := by
    have hgp_7 : getPolyTy? pc.bundle optTv0Id = .ok (.Adt optDeclId [0] [] []) := by
      rw [getPolyTy?_eq_of_eq hpoly]; rfl
    have hadt_opt : findAdt? pc.bundle optDeclId = .ok optAdtDecl := by
      rw [findAdt?_eq_of_eq hadts]; rfl
    have hgp_0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0) := by
      rw [getPolyTy?_eq_of_eq hpoly]; rfl
    have hgp_u32 : getPolyTy? pc.bundle u32Id = .ok (.Int scU32Int) := by
      rw [getPolyTy?_eq_of_eq hpoly]; rfl
    have hpo_u32 : r_u32.isPointeeOnly = false ∧ r_u32.nicheTree = .none ∧ r_u32.poTree = .plain := by
      have h0 := hres_u32; unfold InstCtx.resolvePoly? at h0
      rw [resolvePoly?_u32_any_env pc.bundle _ κ0.monoEnv false false 63 0 true true true true hgp_u32] at h0
      unfold MiniRust.Poly.resolvePoly? at h0; rw [hgp_u32] at h0
      dsimp only [bind, Except.bind] at h0; injection h0 with hr; rw [← hr]; exact ⟨rfl, rfl, rfl⟩
    have htv0_63 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_opt.monoEnv tv0Id
        (false || !adtUsesTypeVarByValue pc.bundle optAdtDecl 0) 63
        (true && pc.bundle.hasPointeeOnly && adtUsesTypeVarByValue pc.bundle optAdtDecl 0 64 true) true = .ok r_u32 := by
      rw [hmono_opt]; exact resolvePoly?_tv0_any_fuel pc.bundle r_u32 hpo_u32.1 hpo_u32.2.1 hpo_u32.2.2 _ 62 _ true hgp_0
    have htv0_62 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_opt.monoEnv tv0Id
        (false || !adtUsesTypeVarByValue pc.bundle optAdtDecl 0) 62
        (false && pc.bundle.hasPointeeOnly && adtUsesTypeVarByValue pc.bundle optAdtDecl 0 64 true) true = .ok r_u32 := by
      rw [hmono_opt]; exact resolvePoly?_tv0_any_fuel pc.bundle r_u32 hpo_u32.1 hpo_u32.2.1 hpo_u32.2.2 _ 61 _ true hgp_0
    obtain ⟨entry, hlook, hpo, _hty_e, hpi_e, _hpo_r⟩ :=
      resolvePoly?_adt_one_lookup pc.bundle κ_opt.monoEnv 63 true true hgp_7 hadt_opt
        (fun inner h => by simp [optAdtDecl] at h) htv0_63 hres_opt_c
    obtain ⟨r_opt63, hres63, _, hr63_pt, _⟩ :=
      resolvePoly?_adt_one_of_lookup pc.bundle κ_opt.monoEnv 62 hgp_7 hadt_opt
        (fun inner h => by simp [optAdtDecl] at h) htv0_62 hlook hpo hpi_e
    exact ⟨r_opt63, hres63, hr63_pt⟩
  obtain ⟨r_opt63, hres_opt_c63_eq, hopt63_pt⟩ := hres_opt_c63
  obtain ⟨r_ref_opt_c, hres_ref_opt_c, hopt_arg_ref_eq_c, _hopt_arg_pt_eq_c⟩ :=
    main_resolve_refMut κ_opt hgp_ref_opt_c hres_opt_c63_eq (hopt63_pt ▸ hopt_pt)
  rw [hopt63_pt] at hopt_arg_ref_eq_c
  have hκ_opt_norm : EnvDynKeysNorm κ_opt.monoEnv :=
    hmono_opt ▸ monoEnv_singleton_dynKeysNorm κ0 harg_nil htr_nil u32Id r_u32 hres_u32
  have hstd_opt := hinst_opt κ_opt fnName_opt fn_opt hκ_opt_norm (hmono_opt ▸ hkey_opt) hfn_opt
  obtain ⟨hwf_fn_opt, hlsz_fn_opt⟩ := function_wf_of_initOk hInit hfn_opt
  obtain ⟨r_opt_ret, hres_opt_ret, hfn_opt_ret⟩ := hstd_opt.locals_ok 0 u32Id (by simp [matchOptPolyFun])
  obtain ⟨r_opt_arg, hres_opt_arg, hfn_opt_arg⟩ := hstd_opt.locals_ok 1 refMutOptTv0Id (by simp [matchOptPolyFun])
  obtain ⟨r_u32_c, hres_u32_c, hu32_c_ty⟩ := swap_resolvePoly?_u32Id hpoly κ_opt
  have hopt_ret_ty : fn_opt.locals.get fn_opt.ret = some r_u32.ty := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_opt.monoEnv u32Id false 64 = .ok r_opt_ret := hres_opt_ret
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_opt.monoEnv u32Id false 64 = .ok r_u32_c := hres_u32_c
    rw [h1] at h0; cases h0
    rw [hstd_opt.ret_eq]; dsimp [matchOptPolyFun] at hfn_opt_ret ⊢
    rw [hu32_c_ty, ← hu32_ty] at hfn_opt_ret; exact hfn_opt_ret
  have hopt_arg_eq : r_opt_arg.ty = .Ptr (.Ref .Mutable r_opt.pointee) := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_opt.monoEnv refMutOptTv0Id false 64 = .ok r_opt_arg := hres_opt_arg
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_opt.monoEnv refMutOptTv0Id false 64 = .ok r_ref_opt_c := hres_ref_opt_c
    rw [h1] at h0; cases h0; exact hopt_arg_ref_eq_c
  rw [hopt_arg_eq] at hfn_opt_arg
  let ptr11 : ThinPointer (BasicProvenance Unit) := { addr := ba11, provenance := some (id11, ()) }
  let ptr12 : ThinPointer (BasicProvenance Unit) := { addr := ba12, provenance := some (id12, ()) }
  let ptr13 : ThinPointer (BasicProvenance Unit) := { addr := ba13, provenance := some (id13, ()) }
  let locs11 := locals0.insertOnly ⟨mkName 11⟩ ptr11
  let locs12 := locs11.insertOnly ⟨mkName 12⟩ ptr12
  have hloc12_get : fr2_end.locals.get ⟨mkName 12⟩ = some ptr12 := by
    rw [hfr2_locs]
    exact (main_specMap_get_insertOnly_ne locs12 ⟨mkName 13⟩ ⟨mkName 12⟩ ptr13 (by decide)).trans
      (main_specMap_get_insertOnly_eq locs11 ⟨mkName 12⟩ ptr12)
  have hloc13_get : fr2_end.locals.get ⟨mkName 13⟩ = some ptr13 := by
    rw [hfr2_locs]; exact main_specMap_get_insertOnly_eq locs12 ⟨mkName 13⟩ ptr13
  refine entails_of_later_entails (lcfg_termInst_call_uninit hwide κ0 γt γf TermPost tid (fun _ _ => iprop(False))
    (callers ++ [caller_fr]) fr2_end up mbb2 tbl
    (.Fun { funId := matchOptFunId, typeArgs := [u32Id], constArgs := [], traitRefs := [] })
    .Rust [.ByValue (.Load (.Local 12))] (.Local 13) 3 none
    fnName_opt .Rust [.ByValue (.Load (.Local ⟨mkName 12⟩))] (.Local ⟨mkName 13⟩)
    _ fn_opt ((matchOptionPolySpec pc (SemCtx.empty (GF := GF)) OptG).spec κ_opt ⟨I, hI, rfl, rfl⟩)
    fnPtr_opt _ hbb2 hlen2 hterm2 hm_term2 rfl hfn_opt hfnptr_opt ?_)
  iintro ⟨Htok0', Hpts0_u', Hcaller_u', Htok13', Hpts13_u', Htok12', Hpts12',
    Hfrag11', #Hinfo11', #Haddr11', Hmut11', #Hinb11', Hpost_ret⟩
  isplitr; · iapply hspec_opt
  let th2 : Thread (BasicMem X86_64) :=
    { stack := (callers ++ [caller_fr]) ++ [fr2_end], state := .Enabled, unwind_payloads := up }
  have hcur2 : th2.curFrame = .ret fr2_end := Thread.curFrame_append_singleton ..
  let al_u32 : Align := (Align.fromBytesConst 4).get (by decide)
  icases stackSlotTok_extract_info id13 .Stack ba13 scU32Int.size al_u32 $$
    Htok13' with ⟨Htok13', #Hinfo13'⟩
  have hloc13_mk : alloc_info (T := X86_64) id13 .Stack ba13 scU32Int.size al_u32 ⊢@{IProp GF}
      localPlace X86_64 fr2_end 13 id13 ba13 r_u32.ty scU32Int.size al_u32 := by
    iintro #Hi; unfold localPlace; isplitr
    · ipureintro; refine ⟨by rw [hfr2_fn]; exact hmfn_13, hloc13_get⟩
    iexact Hi
  ihave #Hloc13' := hloc13_mk $$ Hinfo13'
  ihave Hpl13 := lplace_local (E := ⊤) κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
    th2 fr2_end 13 id13 ba13 r_u32.ty scU32Int.size al_u32 hcur2 $$ Hloc13'
  iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
    [Htok0' Hpts0_u' Hcaller_u' Htok13' Hpts13_u' Htok12' Hpts12' Hfrag11' Hmut11' Hpost_ret] Hpl13
  iintro %p13 %ty13 ⟨%hp13, %hty13⟩
  subst hp13 hty13
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitl [Hpts13_u']; · iexact Hpts13_u'
  icases stackSlotTok_extract_info id12 .Stack ba12 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) $$
    Htok12' with ⟨Htok12', #Hinfo12'⟩
  have hloc12_mk : alloc_info (T := X86_64) id12 .Stack ba12 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ⊢@{IProp GF}
      localPlace X86_64 fr2_end 12 id12 ba12 (.Ptr (.Ref .Mutable r_opt.pointee)) (Target.ptrSize X86_64) (Target.ptrAlign X86_64) := by
    iintro #Hi; unfold localPlace; isplitr
    · ipureintro; refine ⟨by rw [hfr2_fn, ← hopt_ref_eq]; exact hmfn_12', hloc12_get⟩
    iexact Hi
  ihave #Hloc12' := hloc12_mk $$ Hinfo12'
  have hpts12_to : live_place_pts X86_64 pc.env (stackPlace id12 ba12) (.own 1)
      (.Ptr (stackPlace id11 ba11).ptr) r_ref_opt.ty ⊢@{IProp GF}
      live_place_pts X86_64 pc.env (stackPlace id12 ba12) (.own 1)
      (.Ptr (stackPlace id11 ba11).ptr) (.Ptr (.Ref .Mutable r_opt.pointee)) := by
    rw [hopt_ref_eq]
  have hpts12_from : live_place_pts X86_64 pc.env (stackPlace id12 ba12) (.own 1)
      (.Ptr (stackPlace id11 ba11).ptr) (.Ptr (.Ref .Mutable r_opt.pointee)) ⊢@{IProp GF}
      live_place_pts X86_64 pc.env (stackPlace id12 ba12) (.own 1)
      (.Ptr (stackPlace id11 ba11).ptr) r_ref_opt.ty := by
    rw [hopt_ref_eq]
  ihave Hpts12_eq := hpts12_to $$ Hpts12'
  iapply (main_largList_one κ0 γt γf TermPost tid th2 (.ByValue (.Load (.Local ⟨mkName 12⟩))))
  have h42_no : (LLBCVal.variant 1 [LLBCVal.int 42]).hasOuterLoan = false := rfl
  have h42_bot : (LLBCVal.variant 1 [LLBCVal.int 42]).hasNoBot = true := rfl
  have h42_uc : (LLBCVal.variant 1 [LLBCVal.int 42]).hasNoOuterUnsafeCell = true := by
    simp [LLBCVal.hasNoOuterUnsafeCell]
  ihave Hlv12 := main_lval_load_refMut hFuel SemCtxOwnValWf.empty κ0 κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
    th2 fr2_end 12 id12 ba12 r_opt.pointee (Target.ptrSize X86_64) (Target.ptrAlign X86_64)
    id11 ba11 optU32Id ℓ11 (.variant 1 [.int 42]) hcur2 (hopt_ref_eq ▸ hwf_ref_opt) hres_opt hopt_lay hopt_pt h42_no h42_bot h42_uc
    (by rw [hopt_pt]; rfl) (Or.inr (by simp [LLBCVal.hasNoOuterAdt])) $$
    Hloc12' Hpts12_eq Haddr11' Hmut11' Hinb11'
  iapply (larg_byValue κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th2
    (.Load (.Local ⟨mkName 12⟩)))
  iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
    [Htok0' Hpts0_u' Hcaller_u' Htok13' Htok12' Hfrag11' Hpost_ret] Hlv12
  iintro %mv12 %mty12 ⟨⟨%hmv12, %hmty12⟩, Hpts12'', Hmut11''⟩
  subst hmv12 hmty12
  have ⟨hba11_inb, hnz11⟩ := main_inbounds_of_alloc_end hpos11 hend11
  have hvv_ref_opt : ⊢@{IProp GF}
      val_valid X86_64 pc.env (.Ptr (stackPlace id11 ba11).ptr) (.Ptr (.Ref .Mutable r_opt.pointee)) := by
    unfold val_valid ptr_valid
    dsimp only [stackPlace, PtrType.metaKind, PtrType.safePointee]
    have hmeta : r_opt.pointee.layout.metaKind = .None := by rw [hopt_pt]; rfl
    rw [hmeta]
    isplitr; · ipureintro; exact hba11_inb
    isplitr; · ipureintro; trivial
    iexists sz_opt, al_opt; ipureintro
    exact ⟨by rw [hopt_pt]; rfl, by rw [hopt_pt]; rfl, hopt_sz_inb, hnz11, hal11, hopt_inh⟩
  iexists r_u32.ty
  isplitr
  · ipureintro
    refine ⟨hwf_fn_opt, hlsz_fn_opt, by rw [hstd_opt.cc_eq]; rfl, hopt_ret_ty, ?_, ?_, ?_⟩
    · rw [hu32_ty]; simp [checkAbiCompatibility, scU32Ty]; rfl
    · simp [hstd_opt.args_eq, matchOptPolyFun]
    · intro loc cval cty hmem
      simp [hstd_opt.args_eq, matchOptPolyFun] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      refine ⟨.Ptr (.Ref .Mutable r_opt.pointee), hfn_opt_arg, ?_, by rw [← hopt_ref_eq]; exact hwf_ref_opt⟩
      unfold checkAbiCompatibility
      have hmk : r_opt.pointee.layout.metaKind = .None := by rw [hopt_pt]; rfl
      simp [PtrType.metaKind, hmk]; rfl
  isplitr
  · unfold listSep; isplitr; · iapply hvv_ref_opt
    unfold listSep; itrivial
  isplitl [Hmut11'']
  · dsimp only [matchOptionPolySpec]
    have hκ_opt_tys : κ_opt.tyArgs = [I] := hI
    rw [hκ_opt_tys]
    iexists ℓ11, (.variant 1 [.int 42]), (stackPlace id11 ba11), sz_opt, al_opt, r_opt
    isplitr
    · ipureintro
      exact ⟨hres_opt_c, hopt_pt, hopt_sz_inb, hba11_inb, hend11, h42_no, h42_bot, h42_uc, Or.inr (by simp [LLBCVal.hasNoOuterAdt])⟩
    iunfold loanMutTok at Hmut11''
    icases Hmut11'' with ⟨%p11', #Haddr11'', Hpl11''⟩
    icases loanAddrTok_agree_wand (GF := GF) $$ Haddr11' Haddr11'' with %hp11_eq
    subst hp11_eq
    ihave Hpl11_c := (main_optU32_to_optTv0_ownValPlace hpoly hadts hFuel κ0 γt (stackPlace id11 ba11)
      hres_u32 hres_opt harg_nil hc_nil htr_nil) $$ Hpl11''
    have hvv_ref_opt_c : ⊢@{IProp GF}
        val_valid X86_64 pc.env (.Ptr (stackPlace id11 ba11).ptr) r_ref_opt_c.ty := by
      rw [hopt_arg_ref_eq_c]; exact hvv_ref_opt
    ihave Hvv_ref_opt := hvv_ref_opt_c
    ihave ⟨Hconc_opt, Hna_opt⟩ := main_refMut_arg_facts κ_opt γt refMutOptTv0Id optTv0Id
      (stackPlace id11 ba11) ℓ11 (.variant 1 [.int 42]) hgp_ref_opt_c hres_ref_opt_c $$
      Haddr11' Hpl11_c Hvv_ref_opt
    isplitl [Hconc_opt]; · iexact Hconc_opt
    isplitl [Hna_opt]; · iexact Hna_opt
    isplitr; · iexact Haddr11'
    isplitr; · iexact Hinb11'
    ipureintro; exact ⟨rfl, rfl⟩
  · iintro %ret_val %caller_th' %hjump Hpost_opt Hpts13_f
    have hjump' : ({ stack := (callers ++ [caller_fr]) ++ [fr2_end], state := ThreadState.Enabled, unwind_payloads := up } : Thread (BasicMem X86_64)).jumpToBlock ⟨mkName 3⟩ = .ret caller_th' := hjump
    rw [Thread.jumpToBlock_append_singleton] at hjump'
    injection hjump' with hth_c'
    subst hth_c'
    iunfold matchOptionPolySpec at Hpost_opt
    icases Hpost_opt with ⟨%n, %d, %data, %ℓ_out, %v_out, ⟨%hrv, %hcan, _⟩, Hconc_out, Hmut11_out, %hopt_g⟩
    iclear Hconc_out
    rcases hopt_g with ⟨hℓ_eq, hv_eq⟩
    rw [hℓ_eq, hv_eq]
    subst hrv
    have hfr3_loc : (fr2_end.jumpToBlock ⟨mkName 3⟩).locals =
        ((locals0.insertOnly ⟨mkName 11⟩ { addr := ba11, provenance := some (id11, ()) }).insertOnly
          ⟨mkName 12⟩ { addr := ba12, provenance := some (id12, ()) }).insertOnly
          ⟨mkName 13⟩ { addr := ba13, provenance := some (id13, ()) } := by
      dsimp [StackFrame.jumpToBlock]; exact hfr2_locs
    rw [show callers ++ [caller_fr] ++ [fr2_end.jumpToBlock ⟨mkName 3⟩] =
        callers ++ [caller_fr, fr2_end.jumpToBlock ⟨mkName 3⟩] from by simp [List.append_assoc]]
    ihave Hpts12''' := hpts12_from $$ Hpts12''
    iapply (main_block3_wp hwide hFuel SemCtxOwnValWf.empty κ0 κ_opt γt γf TermPost tid callers
      caller_fr (fr2_end.jumpToBlock ⟨mkName 3⟩) up nb ub caller_ret_ptr ret_ptr mainFn hstd
      (by dsimp [StackFrame.jumpToBlock]; exact hfr2_fn)
      (by dsimp [StackFrame.jumpToBlock]; exact hfr2_pop)
      rfl rfl locals0 hloc0_entries id0 sz0 al0 hret_prov hret_pos hret_al
      id11 id12 id13 ba11 ba12 ba13 hres_unit hunit_ty hunit_lay hres_u32 hu32_lay
      hres_opt hopt_lay hres_ref_opt href_opt_lay hfr3_loc
      n ℓ11 (.variant 1 [.int 42]) h42_no h42_bot h42_uc
      ⟨r_opt, hres_opt_c, rfl, (by rw [hopt_pt]; rfl), Or.inr (by simp [LLBCVal.hasNoOuterAdt])⟩)
    iframe Htok0' Hpts0_u' Hcaller_u' Htok13' Hpts13_f Htok12' Hpts12''' Hfrag11' Hinfo11' Hmut11_out Hpost_ret

/-- Verified Block 2 of `mainPolyFun`: unpack `ℓ7, ℓ6`, `StorageDead 10..6`, `StorageLive 11`,
    `Assign 11 Some(42)`, `StorageLive 12`, `Assign 12 (&mut 11)`, `StorageLive 13`,
    call `match_option<u32>(&mut 11)` into `13` and jump to Block 3 (`main_block3_wp`). -/
private theorem main_block2_wp
    {pc : ProgCtx X86_64} {tbl : MonoTables}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (hwide : Target.WidePtrWf X86_64)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hInit : pc.env.prog.InitOk X86_64 = true)
    (κ0 κ_pair : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF)))
    (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (caller_fr fr2 : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
    (mainFn : Function)
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl mainPolyFun κ0.monoEnv mainFn)
    (harg_nil : κ0.tyArgs = []) (hc_nil : κ0.constArgs = []) (htr_nil : κ0.traitArgs = [])
    (hinst_swap : ∀ (κ : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF))) (fnName : FnName) (func : Function),
      EnvDynKeysNorm κ.monoEnv →
      tbl.fnOfKey { funId := swapFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl swapPolyFun κ.monoEnv func)
    (hinst_opt : ∀ (κ : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF))) (fnName : FnName) (func : Function),
      EnvDynKeysNorm κ.monoEnv →
      tbl.fnOfKey { funId := matchOptFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl matchOptPolyFun κ.monoEnv func)
    (hfn_ptrs : ∀ {fnName func}, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hfr2_fn : fr2.func = mainFn)
    (hfr2_pop : fr2.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hfr2_blk : fr2.next_block = ⟨mkName 2⟩)
    (hfr2_stmt : fr2.next_stmt = 0)
    (locals0 : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hloc0_entries : locals0.entries = [(⟨mkName 0⟩, ret_ptr)])
    (id0 : AllocId) (sz0 : Size) (al0 : Align)
    (hret_prov : ret_ptr.provenance = some (id0, ()))
    (hret_pos : 0 < ret_ptr.addr) (hret_al : al0.isAligned ret_ptr.addr = true)
    (id6 id7 id8 id9 id10 : AllocId) (ba6 ba7 ba8 ba9 ba10 : Address)
    {r_unit r_pair r_ref_pair : ResolvedTy}
    {sz_pair sz_ref_pair : Size} {al_pair al_ref_pair : Align}
    (hres_unit : κ0.resolvePoly? unitId false 64 = .ok r_unit)
    (hunit_ty : r_unit.ty = MiniRust.unitTy)
    (hunit_lay : r_unit.ty.layout? X86_64 = some (.Sized sz0 al0))
    (hres_pair : κ0.resolvePoly? pairId false 64 = .ok r_pair)
    (hpair_lay : r_pair.ty.layout? X86_64 = some (.Sized sz_pair al_pair))
    (hres_pair_c : ∃ rc, κ_pair.resolvePoly? tv0Id false 64 = .ok rc ∧ rc.ty = r_pair.ty ∧
      rc.pointee.layout.isSized = true ∧ rc.pointee.freeze = r_pair.pointee.freeze)
    (hres_ref_pair : κ0.resolvePoly? refMutPairId false 64 = .ok r_ref_pair)
    (href_pair_lay : r_ref_pair.ty.layout? X86_64 = some (.Sized sz_ref_pair al_ref_pair))
    (hfr2_locs : fr2.locals =
      ((((locals0.insertOnly ⟨mkName 6⟩ { addr := ba6, provenance := some (id6, ()) }).insertOnly
        ⟨mkName 7⟩ { addr := ba7, provenance := some (id7, ()) }).insertOnly
        ⟨mkName 8⟩ { addr := ba8, provenance := some (id8, ()) }).insertOnly
        ⟨mkName 9⟩ { addr := ba9, provenance := some (id9, ()) }).insertOnly
        ⟨mkName 10⟩ { addr := ba10, provenance := some (id10, ()) })
    (ℓ6 ℓ7 : Loan) (v6_a v7_a : LLBCVal)
    (hv6_no : v6_a.hasOuterLoan = false) (hv6_bot : v6_a.hasNoBot = true) (hv6_uc : v6_a.hasNoOuterUnsafeCell = true)
    (hv7_no : v7_a.hasOuterLoan = false) (hv7_bot : v7_a.hasNoBot = true) (hv7_uc : v7_a.hasNoOuterUnsafeCell = true)
    (hv6_adt : r_pair.pointee.freeze = true ∨ v6_a.hasNoOuterAdt = true)
    (hv7_adt : r_pair.pointee.freeze = true ∨ v7_a.hasNoOuterAdt = true) :
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 ∗
    live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
    live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
    stackSlotTok X86_64 id10 .Stack ba10 sz0 al0 ∗
    live_place_pts X86_64 pc.env (stackPlace id10 ba10) (.own 1) (.Tuple []) r_unit.ty ∗
    stackSlotTok X86_64 id9 .Stack ba9 sz_ref_pair al_ref_pair ∗
    live_place_pts X86_64 pc.env (stackPlace id9 ba9) (.own 1) (.Ptr (stackPlace id7 ba7).ptr) r_ref_pair.ty ∗
    stackSlotTok X86_64 id8 .Stack ba8 sz_ref_pair al_ref_pair ∗
    live_place_pts X86_64 pc.env (stackPlace id8 ba8) (.own 1) (.Ptr (stackPlace id6 ba6).ptr) r_ref_pair.ty ∗
    locOwn (GF := GF) γf (.alloc id7) pairId (.loanMut ℓ7) ∗
    alloc_info (T := X86_64) id7 .Stack ba7 sz_pair al_pair ∗
    (ℓ7 ↦mut[κ_pair, γt, tv0Id] v7_a) ∗
    locOwn (GF := GF) γf (.alloc id6) pairId (.loanMut ℓ6) ∗
    alloc_info (T := X86_64) id6 .Stack ba6 sz_pair al_pair ∗
    (ℓ6 ↦mut[κ_pair, γt, tv0Id] v6_a) ∗
    (∀ (ret_val : MrValue) (caller_th' : Thread (BasicMem X86_64)),
      ⌜({ stack := callers ++ [caller_fr], state := ThreadState.Enabled, unwind_payloads := up } :
          Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
      mainSpec.Post γt ret_val -∗
      NaPool γt F -∗
      live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val r_unit.ty -∗
      threadWP pc.env TermPost tid caller_th') ⊢@{IProp GF}
      LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr, fr2], state := .Enabled, unwind_payloads := up } := by
  obtain ⟨r_u32, hres_u32, hu32_ty⟩ := swap_resolvePoly?_u32Id hpoly κ0
  have hu32_lay : r_u32.ty.layout? X86_64 = some (.Sized scU32Int.size ((Align.fromBytesConst 4).get (by decide))) := by
    rw [hu32_ty]; rfl
  obtain ⟨r_opt, hres_opt, hmfn_11⟩ := hstd.locals_ok 11 optU32Id (by simp [mainPolyFun])
  obtain ⟨sz_opt, al_opt, hopt_wf, hopt_lay, hopt_pt, hopt_inh, hopt_sz_inb⟩ :=
    main_optU32_wf_and_inhabited hpoly hadts κ0 hres_opt
  have hgp_ref_opt : getPolyTy? pc.bundle refMutOptU32Id = .ok (.Ref .Mutable optU32Id) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hres_opt_63 : ∃ r_opt63,
      MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv optU32Id false 63 false false = .ok r_opt63 ∧
      r_opt63.pointee = r_opt.pointee := by
    have hgp_opt : getPolyTy? pc.bundle optU32Id = .ok (.Adt optDeclId [3] [] []) := by
      rw [getPolyTy?_eq_of_eq hpoly]; rfl
    have hadt_opt : findAdt? pc.bundle optDeclId = .ok optAdtDecl := by
      rw [findAdt?_eq_of_eq hadts]; rfl
    have hgp_u32 : getPolyTy? pc.bundle u32Id = .ok (.Int scU32Int) := by
      rw [getPolyTy?_eq_of_eq hpoly]; rfl
    have hru_63 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv u32Id
        (false || !adtUsesTypeVarByValue pc.bundle optAdtDecl 0) 63
        (true && pc.bundle.hasPointeeOnly && adtUsesTypeVarByValue pc.bundle optAdtDecl 0 64 true) true = .ok r_u32 := by
      rw [resolvePoly?_u32_any_env pc.bundle _ κ0.monoEnv _ false 62 63 _ true true true hgp_u32]
      exact hres_u32
    have hru_62 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv u32Id
        (false || !adtUsesTypeVarByValue pc.bundle optAdtDecl 0) 62
        (false && pc.bundle.hasPointeeOnly && adtUsesTypeVarByValue pc.bundle optAdtDecl 0 64 true) true = .ok r_u32 := by
      rw [resolvePoly?_u32_any_env pc.bundle _ κ0.monoEnv _ false 61 63 _ true true true hgp_u32]
      exact hres_u32
    obtain ⟨entry, hlook, hpo, _hty_e, hpi_e, _hpo_r⟩ :=
      resolvePoly?_adt_one_lookup pc.bundle κ0.monoEnv 63 true true hgp_opt hadt_opt
        (fun inner h => by simp [optAdtDecl] at h) hru_63 hres_opt
    obtain ⟨r_opt63, hres63, _, hr63_pt, _⟩ :=
      resolvePoly?_adt_one_of_lookup pc.bundle κ0.monoEnv 62 hgp_opt hadt_opt
        (fun inner h => by simp [optAdtDecl] at h) hru_62 hlook hpo hpi_e
    exact ⟨r_opt63, hres63, hr63_pt⟩
  obtain ⟨r_opt63, hres_opt_63_eq, hopt63_pt⟩ := hres_opt_63
  obtain ⟨r_ref_opt, hres_ref_opt, hopt_ref_eq, _hopt_ref_pt⟩ :=
    main_resolve_refMut κ0 hgp_ref_opt hres_opt_63_eq (hopt63_pt ▸ hopt_pt)
  rw [hopt63_pt] at hopt_ref_eq
  have href_opt_lay : r_ref_opt.ty.layout? X86_64 =
      some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)) := by
    have hmk : r_opt.pointee.layout.metaKind = .None := by rw [hopt_pt]; rfl
    rw [hopt_ref_eq]
    simp [Ty.layout?, PtrType.metaKind, hmk]
  have hwf_ref_opt : r_ref_opt.ty.Wf X86_64 pc.env.prog := κ0.resolvePoly?_ty_wf hres_ref_opt
  have hwf_u32 : r_u32.ty.Wf X86_64 pc.env.prog := κ0.resolvePoly?_ty_wf hres_u32
  have hwf_opt_ty : r_opt.ty.Wf X86_64 pc.env.prog := hopt_wf
  obtain ⟨ms0, ms1, ms2, ms3, ms4, ms5, ms6, ms7, ms8, ms9, varTy, fnName_opt, fn_opt, mKind2,
      hmbb2_get, hms6_eq, hkey_opt, hfn_opt,
      hst0, hst1, hst2, hst3, hst4, hst5, hst6, hst7, hst8, hst9, hterm2⟩ :=
    main_bb2_stmts_inst hpoly hadts hstd hres_opt hres_u32
  let mbb2' : BasicBlock := ⟨[ms0, ms1, ms2, ms3, ms4, ms5, ms6, ms7, ms8, ms9],
    .Call (.Constant (.FnPointer fnName_opt) (.Ptr .FnPtr)) .Rust
      [.ByValue (.Load (.Local ⟨mkName 12⟩))] (.Local ⟨mkName 13⟩) (some ⟨mkName 3⟩) none, mKind2⟩
  have hfr2_bb : fr2.func.blocks.get fr2.next_block = some mbb2' := by
    rw [hfr2_fn, hfr2_blk]; exact hmbb2_get
  obtain ⟨fnPtr_opt, hfnptr_opt⟩ := hfn_ptrs hfn_opt
  obtain ⟨r_0, hres_0, hmfn_0⟩ := hstd.locals_ok 0 unitId (by simp [mainPolyFun])
  have hr0_eq : r_0 = r_unit := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_0 := hres_0
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
    rw [h1] at h0; cases h0; rfl
  rw [hr0_eq] at hmfn_0
  obtain ⟨r_6, hres_6, hmfn_6⟩ := hstd.locals_ok 6 pairId (by simp [mainPolyFun])
  have hr6_eq : r_6 = r_pair := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv pairId false 64 = .ok r_6 := hres_6
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv pairId false 64 = .ok r_pair := hres_pair
    rw [h1] at h0; cases h0; rfl
  rw [hr6_eq] at hmfn_6
  obtain ⟨r_7, hres_7, hmfn_7⟩ := hstd.locals_ok 7 pairId (by simp [mainPolyFun])
  have hr7_eq : r_7 = r_pair := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv pairId false 64 = .ok r_7 := hres_7
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv pairId false 64 = .ok r_pair := hres_pair
    rw [h1] at h0; cases h0; rfl
  rw [hr7_eq] at hmfn_7
  obtain ⟨r_8, hres_8, hmfn_8⟩ := hstd.locals_ok 8 refMutPairId (by simp [mainPolyFun])
  have hr8_eq : r_8 = r_ref_pair := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutPairId false 64 = .ok r_8 := hres_8
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutPairId false 64 = .ok r_ref_pair := hres_ref_pair
    rw [h1] at h0; cases h0; rfl
  rw [hr8_eq] at hmfn_8
  obtain ⟨r_9, hres_9, hmfn_9⟩ := hstd.locals_ok 9 refMutPairId (by simp [mainPolyFun])
  have hr9_eq : r_9 = r_ref_pair := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutPairId false 64 = .ok r_9 := hres_9
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutPairId false 64 = .ok r_ref_pair := hres_ref_pair
    rw [h1] at h0; cases h0; rfl
  rw [hr9_eq] at hmfn_9
  obtain ⟨r_10, hres_10, hmfn_10⟩ := hstd.locals_ok 10 unitId (by simp [mainPolyFun])
  have hr10_eq : r_10 = r_unit := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_10 := hres_10
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
    rw [h1] at h0; cases h0; rfl
  rw [hr10_eq] at hmfn_10
  obtain ⟨r_12, hres_12, hmfn_12⟩ := hstd.locals_ok 12 refMutOptU32Id (by simp [mainPolyFun])
  have hr12_eq : r_12 = r_ref_opt := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutOptU32Id false 64 = .ok r_12 := hres_12
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutOptU32Id false 64 = .ok r_ref_opt := hres_ref_opt
    rw [h1] at h0; cases h0; rfl
  rw [hr12_eq] at hmfn_12
  obtain ⟨r_13, hres_13, hmfn_13⟩ := hstd.locals_ok 13 u32Id (by simp [mainPolyFun])
  have hr13_eq : r_13 = r_u32 := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv u32Id false 64 = .ok r_13 := hres_13
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv u32Id false 64 = .ok r_u32 := hres_u32
    rw [h1] at h0; cases h0; rfl
  rw [hr13_eq] at hmfn_13
  -- Set up local-map removal identities for StorageDead 10..6
  let ptr6 : ThinPointer (BasicProvenance Unit) := { addr := ba6, provenance := some (id6, ()) }
  let ptr7 : ThinPointer (BasicProvenance Unit) := { addr := ba7, provenance := some (id7, ()) }
  let ptr8 : ThinPointer (BasicProvenance Unit) := { addr := ba8, provenance := some (id8, ()) }
  let ptr9 : ThinPointer (BasicProvenance Unit) := { addr := ba9, provenance := some (id9, ()) }
  let ptr10 : ThinPointer (BasicProvenance Unit) := { addr := ba10, provenance := some (id10, ()) }
  let locs6 := locals0.insertOnly ⟨mkName 6⟩ ptr6
  let locs7 := locs6.insertOnly ⟨mkName 7⟩ ptr7
  let locs8 := locs7.insertOnly ⟨mkName 8⟩ ptr8
  let locs9 := locs8.insertOnly ⟨mkName 9⟩ ptr9
  have hnot0 : ∀ (k : Nat), (⟨mkName k⟩ : LocalName) ≠ ⟨mkName 0⟩ → ∀ p ∈ locals0.entries, p.1 ≠ ⟨mkName k⟩ :=
    fun k hne p hp => by rw [hloc0_entries, List.mem_singleton] at hp; subst hp; exact hne.symm
  have hnot7 : ∀ p ∈ locs6.entries, p.1 ≠ ⟨mkName 7⟩ :=
    main_specMap_not_mem_insertOnly locals0 ⟨mkName 6⟩ ⟨mkName 7⟩ ptr6 (by simp [mkName]) (hnot0 7 (by decide))
  have hnot8 : ∀ p ∈ locs7.entries, p.1 ≠ ⟨mkName 8⟩ :=
    main_specMap_not_mem_insertOnly locs6 ⟨mkName 7⟩ ⟨mkName 8⟩ ptr7 (by simp [mkName])
      (main_specMap_not_mem_insertOnly locals0 ⟨mkName 6⟩ ⟨mkName 8⟩ ptr6 (by simp [mkName]) (hnot0 8 (by decide)))
  have hnot9 : ∀ p ∈ locs8.entries, p.1 ≠ ⟨mkName 9⟩ :=
    main_specMap_not_mem_insertOnly locs7 ⟨mkName 8⟩ ⟨mkName 9⟩ ptr8 (by simp [mkName])
      (main_specMap_not_mem_insertOnly locs6 ⟨mkName 7⟩ ⟨mkName 9⟩ ptr7 (by simp [mkName])
        (main_specMap_not_mem_insertOnly locals0 ⟨mkName 6⟩ ⟨mkName 9⟩ ptr6 (by simp [mkName]) (hnot0 9 (by decide))))
  have hnot10 : ∀ p ∈ locs9.entries, p.1 ≠ ⟨mkName 10⟩ :=
    main_specMap_not_mem_insertOnly locs8 ⟨mkName 9⟩ ⟨mkName 10⟩ ptr9 (by simp [mkName])
      (main_specMap_not_mem_insertOnly locs7 ⟨mkName 8⟩ ⟨mkName 10⟩ ptr8 (by simp [mkName])
        (main_specMap_not_mem_insertOnly locs6 ⟨mkName 7⟩ ⟨mkName 10⟩ ptr7 (by simp [mkName])
          (main_specMap_not_mem_insertOnly locals0 ⟨mkName 6⟩ ⟨mkName 10⟩ ptr6 (by simp [mkName]) (hnot0 10 (by decide)))))
  have hrem10 : fr2.locals.remove ⟨mkName 10⟩ = (some ptr10, locs9) := by
    rw [hfr2_locs]; exact main_specMap_remove_insertOnly_of_not_mem locs9 ⟨mkName 10⟩ ptr10 hnot10
  have hrem9 : locs9.remove ⟨mkName 9⟩ = (some ptr9, locs8) :=
    main_specMap_remove_insertOnly_of_not_mem locs8 ⟨mkName 9⟩ ptr9 hnot9
  have hrem8 : locs8.remove ⟨mkName 8⟩ = (some ptr8, locs7) :=
    main_specMap_remove_insertOnly_of_not_mem locs7 ⟨mkName 8⟩ ptr8 hnot8
  have hrem7 : locs7.remove ⟨mkName 7⟩ = (some ptr7, locs6) :=
    main_specMap_remove_insertOnly_of_not_mem locs6 ⟨mkName 7⟩ ptr7 hnot7
  have hrem6 : locs6.remove ⟨mkName 6⟩ = (some ptr6, locals0) :=
    main_specMap_remove_insertOnly_of_not_mem locals0 ⟨mkName 6⟩ ptr6 (hnot0 6 (by decide))
  -- Unpack local 7 and local 6 before stepping
  iintro ⟨Htok0, Hpts0_u, Hcaller_u, Htok10, Hpts10, Htok9, Hpts9, Htok8, Hpts8,
    Hfrag7, #Hinfo7, Hmut7, Hfrag6, #Hinfo6, Hmut6, Hpost_ret⟩
  have hres_pair_c7 : ∃ rc, κ_pair.resolvePoly? tv0Id false 64 = .ok rc ∧ rc.ty = r_pair.ty ∧
      rc.pointee.layout.isSized = true ∧ (rc.pointee.freeze = true ∨ v7_a.hasNoOuterAdt = true) := by
    obtain ⟨rc, hrc, hrc_ty, hrc_sz, hrc_fr⟩ := hres_pair_c
    exact ⟨rc, hrc, hrc_ty, hrc_sz, hrc_fr ▸ hv7_adt⟩
  have hres_pair_c6 : ∃ rc, κ_pair.resolvePoly? tv0Id false 64 = .ok rc ∧ rc.ty = r_pair.ty ∧
      rc.pointee.layout.isSized = true ∧ (rc.pointee.freeze = true ∨ v6_a.hasNoOuterAdt = true) := by
    obtain ⟨rc, hrc, hrc_ty, hrc_sz, hrc_fr⟩ := hres_pair_c
    exact ⟨rc, hrc, hrc_ty, hrc_sz, hrc_fr ▸ hv6_adt⟩
  ihave Hup7 := main_lupd_unpack_loanMut hFuel SemCtxOwnValWf.empty κ0 κ_pair γt γf id7 ba7 pairId tv0Id ℓ7 v7_a
    hres_pair hpair_lay hres_pair_c7 hv7_no hv7_bot hv7_uc $$ [Hfrag7 Hmut7]
  · isplitr; · iexact Hinfo7
    iframe Hfrag7 Hmut7
  iapply (LCfgWP_lupd κ0 γt γf TermPost tid) $$ [Hup7]
  · iexact Hup7
  iintro ⟨Htok7, %mv7, Hpts7⟩
  ihave Hup6 := main_lupd_unpack_loanMut hFuel SemCtxOwnValWf.empty κ0 κ_pair γt γf id6 ba6 pairId tv0Id ℓ6 v6_a
    hres_pair hpair_lay hres_pair_c6 hv6_no hv6_bot hv6_uc $$ [Hfrag6 Hmut6]
  · isplitr; · iexact Hinfo6
    iframe Hfrag6 Hmut6
  iapply (LCfgWP_lupd κ0 γt γf TermPost tid) $$ [Hup6]
  · iexact Hup6
  iintro ⟨Htok6, %mv6, Hpts6⟩
  -- Build statement Frames & TermCont for Block 2
  let fr2_1 : StackFrame (BasicMem X86_64) := { fr2 with locals := locs9, next_stmt := fr2.next_stmt + 1 }
  let fr2_2 : StackFrame (BasicMem X86_64) := { fr2_1 with locals := locs8, next_stmt := fr2_1.next_stmt + 1 }
  let fr2_3 : StackFrame (BasicMem X86_64) := { fr2_2 with locals := locs7, next_stmt := fr2_2.next_stmt + 1 }
  let fr2_4 : StackFrame (BasicMem X86_64) := { fr2_3 with locals := locs6, next_stmt := fr2_3.next_stmt + 1 }
  let fr2_5 : StackFrame (BasicMem X86_64) := { fr2_4 with locals := locals0, next_stmt := fr2_4.next_stmt + 1 }
  -- Prove terminator WP parameterized over id11, ba11, id12, ba12, id13, ba13, ℓ11
  let fr2_end_fn : AllocId → AllocId → AllocId → Address → Address → Address → StackFrame (BasicMem X86_64) :=
    fun id11 id12 id13 ba11 ba12 ba13 =>
      { fr2_5 with
        locals := ((locals0.insertOnly ⟨mkName 11⟩ { addr := ba11, provenance := some (id11, ()) }).insertOnly
          ⟨mkName 12⟩ { addr := ba12, provenance := some (id12, ()) }).insertOnly
          ⟨mkName 13⟩ { addr := ba13, provenance := some (id13, ()) },
        next_stmt := fr2_5.next_stmt + 1 + 1 + 1 + 1 + 1 }
  let th2_end_fn : AllocId → AllocId → AllocId → Address → Address → Address → Thread (BasicMem X86_64) :=
    fun id11 id12 id13 ba11 ba12 ba13 =>
      { stack := callers ++ [caller_fr, fr2_end_fn id11 id12 id13 ba11 ba12 ba13],
        state := .Enabled, unwind_payloads := up }
  let TermCont : Thread (BasicMem X86_64) → IProp GF := fun th =>
    iprop(∃ (id11 id12 id13 : AllocId) (ba11 ba12 ba13 : Address) (ℓ11 : Loan),
      ⌜0 < ba11 ∧ al_opt.isAligned ba11 = true ∧
        SpecInt.inBounds (ba11 + sz_opt.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
        0 < ba12 ∧ 0 < ba13 ∧
        th = th2_end_fn id11 id12 id13 ba11 ba12 ba13⌝ ∗
      stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 ∗
      live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
      stackSlotTok X86_64 id13 .Stack ba13 scU32Int.size ((Align.fromBytesConst 4).get (by decide)) ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id13 ba13) (.own 1) r_u32.ty ∗
      stackSlotTok X86_64 id12 .Stack ba12 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
      live_place_pts X86_64 pc.env (stackPlace id12 ba12) (.own 1) (.Ptr (stackPlace id11 ba11).ptr) r_ref_opt.ty ∗
      locOwn (GF := GF) γf (.alloc id11) optU32Id (.loanMut ℓ11) ∗
      alloc_info (T := X86_64) id11 .Stack ba11 sz_opt al_opt ∗
      (ℓ11 ↦addr stackPlace id11 ba11) ∗
      (ℓ11 ↦mut[κ0, γt, optU32Id] (.variant 1 [.int 42])) ∗
      live_place_inbounds X86_64 (stackPlace id11 ba11) sz_opt ∗
      (∀ (ret_val : MrValue) (caller_th' : Thread (BasicMem X86_64)),
        ⌜({ stack := callers ++ [caller_fr], state := ThreadState.Enabled, unwind_payloads := up } :
            Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        mainSpec.Post γt ret_val -∗
        NaPool γt F -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val r_unit.ty -∗
        threadWP pc.env TermPost tid caller_th'))
  have hret_term : ∀ callers' fr' up',
      fr'.func.blocks.get fr'.next_block = some mbb2' →
      (fr'.next_stmt == mbb2'.statements.len) = true →
      TermCont { stack := callers' ++ [fr'], state := .Enabled, unwind_payloads := up' } ⊢@{IProp GF}
        LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := callers' ++ [fr'], state := .Enabled, unwind_payloads := up' } := by
    intro callers' fr' up' hbb' hlen'
    iintro ⟨%id11, %id12, %id13, %ba11, %ba12, %ba13, %ℓ11,
      ⟨%hpos11, %hal11, %hend11, %hpos12, %hpos13, %hth_eq⟩,
      Htok0', Hpts0_u', Hcaller_u', Htok13', Hpts13_u', Htok12', Hpts12',
      Hfrag11', #Hinfo11', #Haddr11', Hmut11', #Hinb11', Hpost_ret'⟩
    have hstk_eq := congrArg Thread.stack hth_eq
    have hup_eq := congrArg Thread.unwind_payloads hth_eq
    dsimp only at hstk_eq hup_eq
    let fr2_end : StackFrame (BasicMem X86_64) :=
      { fr2_5 with
        locals := ((locals0.insertOnly ⟨mkName 11⟩ { addr := ba11, provenance := some (id11, ()) }).insertOnly
          ⟨mkName 12⟩ { addr := ba12, provenance := some (id12, ()) }).insertOnly
          ⟨mkName 13⟩ { addr := ba13, provenance := some (id13, ()) },
        next_stmt := fr2_5.next_stmt + 1 + 1 + 1 + 1 + 1 }
    have hcons : callers' = callers ++ [caller_fr] ∧ fr' = fr2_end := by
      have hrev := congrArg List.reverse hstk_eq
      dsimp only [th2_end_fn] at hrev
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at hrev
      injection hrev with h1 h2
      exact ⟨by simpa [List.reverse_append] using congrArg List.reverse h2, h1⟩
    rcases hcons with ⟨rfl, rfl⟩
    rw [hup_eq]
    rw [show callers ++ [caller_fr] ++ [fr2_end] = (callers ++ [caller_fr]) ++ [fr2_end] from rfl]
    have hfr2_end_fn : fr2_end.func = mainFn := by
      dsimp [fr2_end, fr2_5, fr2_4, fr2_3, fr2_2, fr2_1]; exact hfr2_fn
    have hfr2_end_pop : fr2_end.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr := by
      dsimp [fr2_end, fr2_5, fr2_4, fr2_3, fr2_2, fr2_1]; exact hfr2_pop
    have hfr2_end_bb : fr2_end.func.blocks.get fr2_end.next_block = some mbb2' := by
      simpa [fr2_end, fr2_5, fr2_4, fr2_3, fr2_2, fr2_1, mbb2'] using hfr2_bb
    iapply (main_bb2_call_wp hpoly hadts hwide hFuel hInit κ0 γt γf TermPost tid callers caller_fr fr2_end
      up nb ub caller_ret_ptr ret_ptr mainFn hstd harg_nil hc_nil htr_nil hinst_swap hinst_opt
      hfr2_end_fn hfr2_end_pop locals0 hloc0_entries id0 sz0 al0 hret_prov hret_pos hret_al
      id11 id12 id13 ba11 ba12 ba13 ℓ11 hres_unit hunit_ty hunit_lay hres_u32 hu32_ty
      hres_opt hopt_wf hopt_lay hopt_pt hopt_inh hopt_sz_inb hres_ref_opt hopt_ref_eq
      href_opt_lay hwf_ref_opt hpos11 hal11 hend11 rfl mbb2' fnName_opt fn_opt fnPtr_opt
      hfr2_end_bb hlen' hterm2 rfl hkey_opt hfn_opt hfnptr_opt)
    iframe Htok0' Hpts0_u' Hcaller_u' Htok13' Hpts13_u' Htok12' Hpts12'
      Hfrag11' Hinfo11' Haddr11' Hmut11' Hinb11' Hpost_ret'
  -- Step through the 10 statements of Block 2!
  rw [show callers ++ [caller_fr, fr2] = (callers ++ [caller_fr]) ++ [fr2] from by simp [List.append_assoc]]
  iapply (lcfg_polyStmtsWP_sound κ0 γt γf TermPost tid _ tbl mbb2' TermCont hret_term
    (.cons hst0 (.cons hst1 (.cons hst2 (.cons hst3 (.cons hst4 (.cons hst5
      (.cons hst6 (.cons hst7 (.cons hst8 (.cons hst9 .nil))))))))))
    [] (callers ++ [caller_fr]) fr2 up rfl hfr2_bb hfr2_stmt)
  -- 2.0..2.4: StorageDead 10, 9, 8, 7, 6
  iapply (main_polyStmtsWP_storageDead_live κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr2 up
    10 r_unit.ty ptr10 locs9 id10 (.Tuple []) hst0
    (by rw [hfr2_fn]; exact hmfn_10) hunit_lay hrem10 rfl) $$ Htok10 [Hpts10]
  · dsimp only [ptr10, stackPlace]; iexact Hpts10
  iapply (main_polyStmtsWP_storageDead_live κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr2_1 up
    9 r_ref_pair.ty ptr9 locs8 id9 (.Ptr (stackPlace id7 ba7).ptr) hst1
    (by simpa [fr2_1, hfr2_fn] using hmfn_9) href_pair_lay hrem9 rfl) $$ Htok9 [Hpts9]
  · dsimp only [ptr9, stackPlace]; iexact Hpts9
  iapply (main_polyStmtsWP_storageDead_live κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr2_2 up
    8 r_ref_pair.ty ptr8 locs7 id8 (.Ptr (stackPlace id6 ba6).ptr) hst2
    (by simpa [fr2_2, fr2_1, hfr2_fn] using hmfn_8) href_pair_lay hrem8 rfl) $$ Htok8 [Hpts8]
  · dsimp only [ptr8, stackPlace]; iexact Hpts8
  iapply (main_polyStmtsWP_storageDead_live κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr2_3 up
    7 r_pair.ty ptr7 locs6 id7 mv7 hst3
    (by simpa [fr2_3, fr2_2, fr2_1, hfr2_fn] using hmfn_7) hpair_lay hrem7 rfl) $$ Htok7 [Hpts7]
  · dsimp only [ptr7, stackPlace]; iexact Hpts7
  iapply (main_polyStmtsWP_storageDead_live κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr2_4 up
    6 r_pair.ty ptr6 locals0 id6 mv6 hst4
    (by simpa [fr2_4, fr2_3, fr2_2, fr2_1, hfr2_fn] using hmfn_6) hpair_lay hrem6 rfl) $$ Htok6 [Hpts6]
  · dsimp only [ptr6, stackPlace]; iexact Hpts6
  -- 2.5: StorageLive 11
  have hget11_none : fr2_5.locals.get ⟨mkName 11⟩ = none :=
    main_specMap_get_none_of_not_mem locals0 ⟨mkName 11⟩ (hnot0 11 (by decide))
  iapply (main_polyStmtsWP_storageLive κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr2_5 up
    11 optU32Id hst5 hres_opt hopt_lay hopt_wf
    (by simpa [fr2_5, fr2_4, fr2_3, fr2_2, fr2_1, hfr2_fn] using hmfn_11) hget11_none)
  iintro %id11 %ba11 ⟨%hpos11, %hal11, %hend11⟩ #Hloc11 Hfrag11
  -- 2.6: Assign 11 Some(42)
  let fr2_6 : StackFrame (BasicMem X86_64) :=
    { fr2_5 with
      locals := locals0.insertOnly ⟨mkName 11⟩ { addr := ba11, provenance := some (id11, ()) }
      next_stmt := fr2_5.next_stmt + 1 }
  have hfacts_opt := main_val_optU32_facts hpoly hadts κ0 γt hres_opt harg_nil hc_nil htr_nil
  have hval_42 : ∀ mSrc,
      ValueInst X86_64 pc.bundle pc.env.prog tbl κ0.monoEnv
        (.Variant optDeclId 1 (.Tuple [.Constant (.Int 42 scU32Int) u32Id] u32Id) optU32Id) mSrc →
      ⊢@{IProp GF} LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          { stack := (callers ++ [caller_fr]) ++ [fr2_6], state := .Enabled, unwind_payloads := up }
          mSrc (fun mv mty => iprop(⌜mv = .Variant 1 (.Tuple [.Int 42]) ∧ mty = r_opt.ty⌝)) := by
    intro mSrc hmSrc
    obtain ⟨varTy', hms_eq⟩ := main_valueInst_optU32_some42 hpoly hadts hres_opt hmSrc
    rw [hms_eq]
    exact main_lval_variant_optU32 κ0 γt γf TermPost tid _ varTy' r_opt.ty
  iapply (main_polyStmtsWP_assign_loc_uninit hFuel SemCtxOwnValWf.empty hwide κ0 γt γf TermPost tid
    (callers ++ [caller_fr]) fr2_6 up 11 optU32Id id11 ba11 hst6 hres_opt hopt_wf
    (.variant 1 [.int 42]) (.Variant 1 (.Tuple [.Int 42])) rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
    (by rw [hopt_pt]; rfl) (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))
    hfacts_opt.2.1 hfacts_opt.2.2 hval_42) $$ Hloc11 Hfrag11
  iintro Hfrag11'
  -- 2.7: StorageLive 12
  let fr2_7 : StackFrame (BasicMem X86_64) := { fr2_6 with next_stmt := fr2_6.next_stmt + 1 }
  let ptr11_n : ThinPointer (BasicProvenance Unit) := { addr := ba11, provenance := some (id11, ()) }
  let locs11 := locals0.insertOnly ⟨mkName 11⟩ ptr11_n
  have hnot12_11 : ∀ p ∈ locs11.entries, p.1 ≠ ⟨mkName 12⟩ :=
    main_specMap_not_mem_insertOnly locals0 ⟨mkName 11⟩ ⟨mkName 12⟩ ptr11_n (by simp [mkName]) (hnot0 12 (by decide))
  have hget12_none : fr2_7.locals.get ⟨mkName 12⟩ = none :=
    main_specMap_get_none_of_not_mem locs11 ⟨mkName 12⟩ hnot12_11
  have href_opt_pt_lay : r_ref_opt.ty.layout? X86_64 =
      some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)) := href_opt_lay
  iapply (main_polyStmtsWP_storageLive_uninit κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr2_7 up
    12 r_ref_opt.ty hst7
    (by simpa [fr2_7, fr2_6, fr2_5, fr2_4, fr2_3, fr2_2, fr2_1, hfr2_fn] using hmfn_12)
    href_opt_pt_lay hwf_ref_opt hget12_none)
  iintro %id12 %ba12 ⟨%hpos12, _hal12, _hend12⟩ Htok12 Hpts12_u
  -- 2.8: Assign 12 (&mut 11)
  let ptr12_n : ThinPointer (BasicProvenance Unit) := { addr := ba12, provenance := some (id12, ()) }
  let locs12 := locs11.insertOnly ⟨mkName 12⟩ ptr12_n
  let fr2_8 : StackFrame (BasicMem X86_64) := { fr2_7 with locals := locs12, next_stmt := fr2_7.next_stmt + 1 }
  have hget12_some : fr2_8.locals.get ⟨mkName 12⟩ = some ptr12_n := by
    dsimp only [fr2_8, locs12]; exact main_specMap_get_insertOnly_eq _ _ _
  icases stackSlotTok_extract_info id12 .Stack ba12 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) $$
    Htok12 with ⟨Htok12, #Hinfo12⟩
  have hloc11_mk : alloc_info (T := X86_64) id11 .Stack ba11 sz_opt al_opt ⊢@{IProp GF}
      localPlace X86_64 fr2_8 11 id11 ba11 r_opt.ty sz_opt al_opt := by
    iintro #Hi; unfold localPlace; isplitr
    · ipureintro; refine ⟨by simpa [fr2_8, fr2_7, fr2_6, fr2_5, fr2_4, fr2_3, fr2_2, fr2_1, hfr2_fn] using hmfn_11, ?_⟩
      dsimp only [fr2_8, locs12, locs11]
      exact main_specMap_get_insertOnly_ne locs11 ⟨mkName 12⟩ ⟨mkName 11⟩ ptr12_n (by decide) |>.trans
        (main_specMap_get_insertOnly_eq _ _ _)
    iexact Hi
  iunfold localPlace at Hloc11
  icases Hloc11 with ⟨_, #Hinfo11⟩
  ihave #Hloc11_28 := hloc11_mk $$ Hinfo11
  iapply (main_polyStmtsWP_assign_addrOf_mut hFuel SemCtxOwnValWf.empty hwide κ0 γt γf TermPost tid
    (callers ++ [caller_fr]) fr2_8 up 12 11 refMutOptU32Id optU32Id id12 ba12 r_ref_opt
    id11 ba11 (.variant 1 [.int 42]) hst8 hopt_ref_eq hres_ref_opt hres_opt hwf_ref_opt hopt_lay hopt_pt hopt_inh
    hpos11 hend11 hal11 hopt_sz_inb rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
    (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))
    (by simpa [fr2_8, fr2_7, fr2_6, fr2_5, fr2_4, fr2_3, fr2_2, fr2_1, hfr2_fn] using hmfn_12)
    hget12_some) $$ Hinfo12 Hpts12_u Hloc11_28 Hfrag11'
  iintro %ℓ11 #Haddr11 Hfrag11'' Hmut11 #Hinb11 Hpts12
  -- 2.9: StorageLive 13
  let fr2_9 : StackFrame (BasicMem X86_64) := { fr2_8 with next_stmt := fr2_8.next_stmt + 1 }
  have hnot13_12 : ∀ p ∈ locs12.entries, p.1 ≠ ⟨mkName 13⟩ :=
    main_specMap_not_mem_insertOnly locs11 ⟨mkName 12⟩ ⟨mkName 13⟩ ptr12_n (by simp [mkName])
      (main_specMap_not_mem_insertOnly locals0 ⟨mkName 11⟩ ⟨mkName 13⟩ ptr11_n (by simp [mkName]) (hnot0 13 (by decide)))
  have hget13_none : fr2_9.locals.get ⟨mkName 13⟩ = none :=
    main_specMap_get_none_of_not_mem locs12 ⟨mkName 13⟩ hnot13_12
  iapply (main_polyStmtsWP_storageLive_uninit κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr2_9 up
    13 r_u32.ty hst9
    (by simpa [fr2_9, fr2_8, fr2_7, fr2_6, fr2_5, fr2_4, fr2_3, fr2_2, fr2_1, hfr2_fn] using hmfn_13)
    hu32_lay hwf_u32 hget13_none)
  iintro %id13 %ba13 ⟨%hpos13, _hal13, _hend13⟩ Htok13 Hpts13_u
  unfold PolyStmtsWP
  iexists id11, id12, id13, ba11, ba12, ba13, ℓ11
  isplitr
  · ipureintro; refine ⟨hpos11, hal11, hend11, hpos12, hpos13, ?_⟩
    simp [th2_end_fn, fr2_end_fn, fr2_9, fr2_8, fr2_7, fr2_6, locs12, locs11, ptr12_n, ptr11_n, List.append_assoc]
  iframe Htok0 Hpts0_u Hcaller_u Htok13 Hpts13_u Htok12 Hpts12 Hfrag11'' Hinfo11 Haddr11 Hmut11 Hinb11 Hpost_ret

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Prove `ℓ1 ≠ ℓ2` from disjoint stack-local ownership (`locOwn γf (.alloc id1)` and `locOwn γf (.alloc id2)`)
    combined with `(ℓ1 ↦addr stackPlace id1 ba1)` and `(ℓ2 ↦addr stackPlace id2 ba2)`. -/
private theorem main_loan_ne_of_locOwn (γf : GName)
    (id1 id2 : AllocId) (ba1 ba2 : Address) (pty1 pty2 : PolyTyId) (v1 v2 : LLBCVal) (ℓ1 ℓ2 : Loan) :
    locOwn (GF := GF) γf (.alloc id1) pty1 v1 -∗
    locOwn (GF := GF) γf (.alloc id2) pty2 v2 -∗
    (ℓ1 ↦addr stackPlace id1 ba1) -∗
    (ℓ2 ↦addr stackPlace id2 ba2) -∗
      ⌜ℓ1 ≠ ℓ2⌝ ∗ locOwn (GF := GF) γf (.alloc id1) pty1 v1 ∗ locOwn (GF := GF) γf (.alloc id2) pty2 v2 := by
  iintro H1 H2 #Ha1 #Ha2
  by_cases hℓ : ℓ1 = ℓ2
  · subst hℓ
    icases loanAddrTok_agree_wand (GF := GF) $$ Ha1 Ha2 with %hp_eq
    have hid_eq : id1 = id2 := by
      have hp' := congrArg (fun p => p.ptr.thin_pointer.provenance) hp_eq
      dsimp [stackPlace] at hp'
      cases hp'; rfl
    subst hid_eq
    unfold locOwn frameMapFrag at *
    icases frameMap_frag_combine $$ H1 H2 with ⟨Hc, _⟩
    ihave %hv := ghost_map_elem_valid $$ Hc
    exfalso
    have hlt := DFrac.valid_own_op hv
    have h1 : (1 : Qp).val = 1 := rfl
    grind
  · isplitr; · ipureintro; exact hℓ
    iframe H1 H2

/-- Pure helper unpacking `ValueInst` for `Pair(a, b)` with `u32` constants. -/
private theorem main_valueInst_pair_consts
    {pc : ProgCtx X86_64} {tbl : MonoTables} {monoEnv : MonoEnv}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    {r_pair : ResolvedTy}
    (hres_pair : MiniRust.Poly.resolvePoly? X86_64 pc.bundle monoEnv pairId false 64 = .ok r_pair)
    {a b : Int} {mSrc : ValueExpr}
    (hv : ValueInst X86_64 pc.bundle pc.env.prog tbl monoEnv
      (.Tuple [.Constant (.Int a scU32Int) u32Id, .Constant (.Int b scU32Int) u32Id] pairId) mSrc) :
    mSrc = .Tuple [.Constant (.Int a) scU32Ty, .Constant (.Int b) scU32Ty] r_pair.ty := by
  cases hv with | tuple _ _ mElems mTy hrt hvl =>
  have hres_pair_ty : MiniRust.Poly.resolvePolyTy? X86_64 pc.bundle monoEnv pairId = .ok r_pair.ty := by
    unfold MiniRust.Poly.resolvePolyTy?
    have hr : MiniRust.Poly.resolvePoly? X86_64 pc.bundle monoEnv pairId false 64 = .ok r_pair := hres_pair
    simp only [hr, Functor.map, Except.map]
  rw [hres_pair_ty] at hrt; cases hrt
  rcases hvl with _ | ⟨_, _, _, _, hva, hvl⟩
  rcases hvl with _ | ⟨_, _, _, _, hvb, hvl⟩
  cases hvl
  rw [main_valueInst_const_u32 hpoly hva, main_valueInst_const_u32 hpoly hvb]

/-- Generic `LValWP` step for `Pair(a, b)` with `u32` constants. -/
private theorem main_lval_pair_consts
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ0 : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (th0 : Thread (BasicMem X86_64)) (a b : Int) (pairTy : MiniRust.Ty) :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th0
        (.Tuple [.Constant (.Int a) scU32Ty, .Constant (.Int b) scU32Ty] pairTy)
        (fun mv mty => iprop(⌜mv = .Tuple [.Int a, .Int b] ∧ mty = pairTy⌝)) := by
  refine lval_tuple κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th0
    [.Constant (.Int a) scU32Ty, .Constant (.Int b) scU32Ty] pairTy _ _ ?_
  refine LValListWP_cons κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₂ := F) th0
    (.Constant (.Int a) scU32Ty) [.Constant (.Int b) scU32Ty] _ emp ?_
  iintro _
  ihave Ha := lval_const_int κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th0 a scU32Ty $$ []
  · itrivial
  iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Ha
  iintro %mva %mtya ⟨%hmva, %_⟩
  subst hmva
  have hb_list : (emp : IProp GF) ⊢@{IProp GF}
      LValListWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th0
        [.Constant (.Int b) scU32Ty]
        (fun mvs => iprop(⌜Value.Tuple (Value.Int a :: mvs) = Value.Tuple [Value.Int a, Value.Int b] ∧ pairTy = pairTy⌝)) := by
    refine LValListWP_cons κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid (F₂ := F) th0
      (.Constant (.Int b) scU32Ty) [] _ emp ?_
    iintro _
    ihave Hb := lval_const_int κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th0 b scU32Ty $$ []
    · itrivial
    iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hb
    iintro %mvb %mtyb ⟨%hmvb, %_⟩
    subst hmvb
    ihave Hnil := LValListWP_nil κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th0 $$ []
    · itrivial
    iapply (LValListWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hnil
    iintro %mvs %hmvs; subst hmvs
    ipureintro; exact ⟨rfl, rfl⟩
  iapply hb_list; itrivial

/-- Shared terminator WP helper for calling `swap<pty>(&mut x1, &mut x2)` into `d` and jumping to `nb`,
    reused identically by Block 0 (`swap<()>`) and Block 1 (`swap<Pair>`). -/
private theorem main_call_swap_wp
    {pc : ProgCtx X86_64} {tbl : MonoTables}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hwide : Target.WidePtrWf X86_64)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hInit : pc.env.prog.InitOk X86_64 = true)
    (κ0 κ_sw : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF)))
    (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (caller_fr fr_end : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (mainFn : Function)
    (pty : PolyTyId)
    (x1 x2 r1 r2 d nb : Nat)
    (id1 id2 id_r1 id_r2 id_d : AllocId)
    (ba1 ba2 ba_r1 ba_r2 ba_d : Address)
    (ℓ1 ℓ2 : Loan) (v1 v2 : LLBCVal)
    {r_unit r_pty r_ref : ResolvedTy}
    {sz0 sz_p : Size} {al0 al_p : Align}
    (I : SemTyInterp X86_64 GF pc) (hvalid : swapValidInst κ_sw)
    (hκ_sw_tys : κ_sw.tyArgs = [I])
    (hκ_sw_mono : κ_sw.monoEnv = { tyArgs := [r_pty], constArgs := [], traitArgs := [] })
    (hI_rty : I.resolvedTy = r_pty)
    (hunit_ty : r_unit.ty = MiniRust.unitTy)
    (hres_pty : κ0.resolvePoly? pty false 64 = .ok r_pty)
    (hpty_lay : r_pty.ty.layout? X86_64 = some (.Sized sz_p al_p))
    (hpty_pt : r_pty.pointee.layout = .Sized sz_p al_p)
    (hpty_inh : r_pty.pointee.inhabited = true)
    (hpty_po : r_pty.isPointeeOnly = false)
    (hpty_nsp : r_pty.ty.hasNoSafePtrs = true)
    (hpty_sz_inb : SpecInt.inBounds sz_p.bytes .Signed (Target.ptrSize X86_64) = true)
    (hpos1 : 0 < ba1) (hal1 : al_p.isAligned ba1 = true)
    (hend1 : SpecInt.inBounds (ba1 + sz_p.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (hpos2 : 0 < ba2) (hal2 : al_p.isAligned ba2 = true)
    (hend2 : SpecInt.inBounds (ba2 + sz_p.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (href_eq : r_ref.ty = .Ptr (.Ref .Mutable r_pty.pointee))
    (hwf_ref : r_ref.ty.Wf X86_64 pc.env.prog)
    (hv1_no : v1.hasOuterLoan = false) (hv1_bot : v1.hasNoBot = true) (hv1_uc : v1.hasNoOuterUnsafeCell = true)
    (hv2_no : v2.hasOuterLoan = false) (hv2_bot : v2.hasNoBot = true) (hv2_uc : v2.hasNoOuterUnsafeCell = true)
    (hv1_adt : r_pty.pointee.freeze = true ∨ v1.hasNoOuterAdt = true)
    (hv2_adt : r_pty.pointee.freeze = true ∨ v2.hasNoOuterAdt = true)
    (hv1_nbot : v1 ≠ .bot) (hv2_nbot : v2 ≠ .bot)
    (hmfn_r1 : mainFn.locals.get ⟨mkName r1⟩ = some r_ref.ty)
    (hmfn_r2 : mainFn.locals.get ⟨mkName r2⟩ = some r_ref.ty)
    (hmfn_d : mainFn.locals.get ⟨mkName d⟩ = some r_unit.ty)
    (hfr_fn : fr_end.func = mainFn)
    (hr1_get : fr_end.locals.get ⟨mkName r1⟩ = some { addr := ba_r1, provenance := some (id_r1, ()) })
    (hr2_get : fr_end.locals.get ⟨mkName r2⟩ = some { addr := ba_r2, provenance := some (id_r2, ()) })
    (hd_get : fr_end.locals.get ⟨mkName d⟩ = some { addr := ba_d, provenance := some (id_d, ()) })
    (mbb : BasicBlock) (fnName_sw : FnName) (fn_sw : Function) (fnPtr_sw : MrThinPtr)
    (hbb : fr_end.func.blocks.get fr_end.next_block = some mbb)
    (hlen : (fr_end.next_stmt == mbb.statements.len) = true)
    (hterm : TermInst X86_64 pc.bundle pc.env.prog tbl κ0.monoEnv
      (.Call (.Fun { funId := swapFunId, typeArgs := [pty], constArgs := [], traitRefs := [] })
        .Rust [.ByValue (.Load (.Local r1)), .ByValue (.Load (.Local r2))] (.Local d) (some nb) none)
      mbb.terminator)
    (hm_term : mbb.terminator = .Call (.Constant (.FnPointer fnName_sw) (.Ptr .FnPtr)) .Rust
      [.ByValue (.Load (.Local ⟨mkName r1⟩)), .ByValue (.Load (.Local ⟨mkName r2⟩))]
      (.Local ⟨mkName d⟩) (some ⟨mkName nb⟩) none)
    (hfn_sw : pc.env.prog.functions.get fnName_sw = some fn_sw)
    (hfnptr_sw : FnPtrDomValid pc.env fnName_sw fnPtr_sw)
    (hstd_sw : StandardFunInst X86_64 pc.bundle pc.env.prog tbl swapPolyFun κ_sw.monoEnv fn_sw)
    (hspec_sw : ⊢@{IProp GF}
      lfn_spec pc TermPost fn_sw
        ((swapPolySpec pc (SemCtx.empty (GF := GF))
          (fun _ _ ℓx ℓy vx vy => iprop(⌜ℓx = ℓ1 ∧ ℓy = ℓ2 ∧ vx = v1 ∧ vy = v2⌝))).spec κ_sw hvalid))
    (htrans : ∀ (γt' : LLBCThreadId) (p : MrPlace) (v : LLBCVal),
      v ≠ .bot → v.hasOuterLoan = false →
      ownValPlace κ0 γt' p pty v ⊢@{IProp GF} ownValPlace κ_sw γt' p tv0Id v)
    (R : IProp GF)
    (hk_cont :
      (R ∗
       stackSlotTok X86_64 id_d .Stack ba_d sz0 al0 ∗
       live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Tuple []) r_unit.ty ∗
       stackSlotTok X86_64 id_r2 .Stack ba_r2 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
       live_place_pts X86_64 pc.env (stackPlace id_r2 ba_r2) (.own 1) (.Ptr (stackPlace id2 ba2).ptr) r_ref.ty ∗
       stackSlotTok X86_64 id_r1 .Stack ba_r1 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
       live_place_pts X86_64 pc.env (stackPlace id_r1 ba_r1) (.own 1) (.Ptr (stackPlace id1 ba1).ptr) r_ref.ty ∗
       locOwn (GF := GF) γf (.alloc id1) pty (.loanMut ℓ1) ∗
       locOwn (GF := GF) γf (.alloc id2) pty (.loanMut ℓ2) ∗
       (ℓ1 ↦mut[κ_sw, γt, tv0Id] v2) ∗
       (ℓ2 ↦mut[κ_sw, γt, tv0Id] v1)) ⊢@{IProp GF}
        LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++ [fr_end.jumpToBlock ⟨mkName nb⟩], state := .Enabled, unwind_payloads := up }) :
    (R ∗
     stackSlotTok X86_64 id_d .Stack ba_d sz0 al0 ∗
     live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) r_unit.ty ∗
     stackSlotTok X86_64 id_r2 .Stack ba_r2 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
     live_place_pts X86_64 pc.env (stackPlace id_r2 ba_r2) (.own 1) (.Ptr (stackPlace id2 ba2).ptr) r_ref.ty ∗
     stackSlotTok X86_64 id_r1 .Stack ba_r1 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
     live_place_pts X86_64 pc.env (stackPlace id_r1 ba_r1) (.own 1) (.Ptr (stackPlace id1 ba1).ptr) r_ref.ty ∗
     locOwn (GF := GF) γf (.alloc id1) pty (.loanMut ℓ1) ∗
     (ℓ1 ↦addr stackPlace id1 ba1) ∗
     (ℓ1 ↦mut[κ0, γt, pty] v1) ∗
     live_place_inbounds X86_64 (stackPlace id1 ba1) sz_p ∗
     locOwn (GF := GF) γf (.alloc id2) pty (.loanMut ℓ2) ∗
     (ℓ2 ↦addr stackPlace id2 ba2) ∗
     (ℓ2 ↦mut[κ0, γt, pty] v2) ∗
     live_place_inbounds X86_64 (stackPlace id2 ba2) sz_p) ⊢@{IProp GF}
      LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [fr_end], state := .Enabled, unwind_payloads := up } := by
  let SwapG : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF)) → LLBCThreadId → Loan → Loan → LLBCVal → LLBCVal → IProp GF :=
    fun _ _ ℓx ℓy vx vy => iprop(⌜ℓx = ℓ1 ∧ ℓy = ℓ2 ∧ vx = v1 ∧ vy = v2⌝)
  let _ := (x1, x2)
  have _ := hκ_sw_mono
  obtain ⟨hwf_fn_sw, hlsz_fn_sw⟩ := function_wf_of_initOk hInit hfn_sw
  obtain ⟨r_sw_ret, hres_sw_ret, hfn_sw_ret⟩ := hstd_sw.locals_ok 0 unitId (by simp [swapPolyFun])
  obtain ⟨r_sw_a1, hres_sw_a1, hfn_sw_a1⟩ := hstd_sw.locals_ok 1 refMutTv0Id (by simp [swapPolyFun])
  obtain ⟨r_sw_a2, hres_sw_a2, hfn_sw_a2⟩ := hstd_sw.locals_ok 2 refMutTv0Id (by simp [swapPolyFun])
  let r_unit_c := (swap_resolvePoly?_unitId hpoly κ_sw).choose
  obtain ⟨hres_unit_c, hunit_c_ty, _⟩ := (swap_resolvePoly?_unitId hpoly κ_sw).choose_spec
  have hsw_ret_ty : fn_sw.locals.get fn_sw.ret = some r_unit.ty := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_sw.monoEnv unitId false 64 = .ok r_sw_ret := hres_sw_ret
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_sw.monoEnv unitId false 64 = .ok r_unit_c := hres_unit_c
    rw [h1] at h0
    have h_eq : r_sw_ret = r_unit_c := Except.ok.inj h0.symm
    rw [h_eq] at hfn_sw_ret
    rw [hstd_sw.ret_eq]; dsimp [swapPolyFun] at hfn_sw_ret ⊢
    rw [hunit_c_ty, ← hunit_ty] at hfn_sw_ret; exact hfn_sw_ret
  have hgp_tv0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hgp_ref_c : getPolyTy? pc.bundle refMutTv0Id = .ok (.Ref .Mutable tv0Id) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hres_tv0_63 : ∃ r_tv0,
      MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_sw.monoEnv tv0Id false 63 false false = .ok r_tv0 ∧
      r_tv0.pointee = r_pty.pointee := by
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp_tv0]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [hκ_sw_mono]
    simp only [List.getElem?_cons_zero, bne_self_eq_false, hpty_po, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨r_tv0, hres_tv0_63_eq, htv0_pt⟩ := hres_tv0_63
  obtain ⟨r_ref_c, hres_ref_c, hsw_ref_eq_c, _hsw_pt_eq_c⟩ :=
    main_resolve_refMut κ_sw hgp_ref_c hres_tv0_63_eq (htv0_pt ▸ hpty_pt)
  rw [htv0_pt] at hsw_ref_eq_c
  have hsw_a1_ty : fn_sw.locals.get ⟨mkName 1⟩ = some (.Ptr (.Ref .Mutable r_pty.pointee)) := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_sw.monoEnv refMutTv0Id false 64 = .ok r_sw_a1 := hres_sw_a1
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_sw.monoEnv refMutTv0Id false 64 = .ok r_ref_c := hres_ref_c
    rw [h1] at h0; cases h0; rw [hsw_ref_eq_c] at hfn_sw_a1; exact hfn_sw_a1
  have hsw_a2_ty : fn_sw.locals.get ⟨mkName 2⟩ = some (.Ptr (.Ref .Mutable r_pty.pointee)) := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_sw.monoEnv refMutTv0Id false 64 = .ok r_sw_a2 := hres_sw_a2
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_sw.monoEnv refMutTv0Id false 64 = .ok r_ref_c := hres_ref_c
    rw [h1] at h0; cases h0; rw [hsw_ref_eq_c] at hfn_sw_a2; exact hfn_sw_a2
  refine entails_of_later_entails (lcfg_termInst_call_uninit hwide κ0 γt γf TermPost tid (fun _ _ => iprop(False))
    (callers ++ [caller_fr]) fr_end up mbb tbl
    (.Fun { funId := swapFunId, typeArgs := [pty], constArgs := [], traitRefs := [] })
    .Rust [.ByValue (.Load (.Local r1)), .ByValue (.Load (.Local r2))] (.Local d) nb none
    fnName_sw .Rust [.ByValue (.Load (.Local ⟨mkName r1⟩)), .ByValue (.Load (.Local ⟨mkName r2⟩))]
    (.Local ⟨mkName d⟩) _ fn_sw ((swapPolySpec pc (SemCtx.empty (GF := GF)) SwapG).spec κ_sw hvalid)
    fnPtr_sw _ hbb hlen hterm hm_term rfl hfn_sw hfnptr_sw ?_)
  iintro ⟨HR, Htok_d, Hpts_d_u, Htok_r2, Hpts_r2, Htok_r1, Hpts_r1,
    Hfrag1, #Haddr1, Hmut1, #Hinb1, Hfrag2, #Haddr2, Hmut2, #Hinb2⟩
  icases main_loan_ne_of_locOwn γf id1 id2 ba1 ba2 pty pty (.loanMut ℓ1) (.loanMut ℓ2) ℓ1 ℓ2 $$
    Hfrag1 Hfrag2 Haddr1 Haddr2 with ⟨%hℓ_ne, Hfrag1, Hfrag2⟩
  isplitr; · iapply hspec_sw
  let th0 : Thread (BasicMem X86_64) :=
    { stack := (callers ++ [caller_fr]) ++ [fr_end], state := .Enabled, unwind_payloads := up }
  have hcur0 : th0.curFrame = .ret fr_end := Thread.curFrame_append_singleton ..
  icases stackSlotTok_extract_info id_d .Stack ba_d sz0 al0 $$ Htok_d with ⟨Htok_d, #Hinfo_d⟩
  have hloc_d_mk : alloc_info (T := X86_64) id_d .Stack ba_d sz0 al0 ⊢@{IProp GF}
      localPlace X86_64 fr_end d id_d ba_d r_unit.ty sz0 al0 := by
    iintro #Hi; unfold localPlace; isplitr
    · ipureintro; exact ⟨by rw [hfr_fn]; exact hmfn_d, hd_get⟩
    iexact Hi
  ihave #Hloc_d := hloc_d_mk $$ Hinfo_d
  ihave Hpl_d := lplace_local (E := ⊤) κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
    th0 fr_end d id_d ba_d r_unit.ty sz0 al0 hcur0 $$ Hloc_d
  iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
    [HR Htok_d Hpts_d_u Htok_r2 Hpts_r2 Htok_r1 Hpts_r1 Hfrag1 Hmut1 Hfrag2 Hmut2] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩
  subst hpd htyd
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitl [Hpts_d_u]; · iexact Hpts_d_u
  icases stackSlotTok_extract_info id_r1 .Stack ba_r1 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) $$
    Htok_r1 with ⟨Htok_r1, #Hinfo_r1⟩
  icases stackSlotTok_extract_info id_r2 .Stack ba_r2 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) $$
    Htok_r2 with ⟨Htok_r2, #Hinfo_r2⟩
  have hloc_r1_mk : alloc_info (T := X86_64) id_r1 .Stack ba_r1 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ⊢@{IProp GF}
      localPlace X86_64 fr_end r1 id_r1 ba_r1 (.Ptr (.Ref .Mutable r_pty.pointee)) (Target.ptrSize X86_64) (Target.ptrAlign X86_64) := by
    iintro #Hi; unfold localPlace; isplitr
    · ipureintro; exact ⟨by rw [hfr_fn, ← href_eq]; exact hmfn_r1, hr1_get⟩
    iexact Hi
  have hloc_r2_mk : alloc_info (T := X86_64) id_r2 .Stack ba_r2 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ⊢@{IProp GF}
      localPlace X86_64 fr_end r2 id_r2 ba_r2 (.Ptr (.Ref .Mutable r_pty.pointee)) (Target.ptrSize X86_64) (Target.ptrAlign X86_64) := by
    iintro #Hi; unfold localPlace; isplitr
    · ipureintro; exact ⟨by rw [hfr_fn, ← href_eq]; exact hmfn_r2, hr2_get⟩
    iexact Hi
  ihave #Hloc_r1 := hloc_r1_mk $$ Hinfo_r1
  ihave #Hloc_r2 := hloc_r2_mk $$ Hinfo_r2
  have hpts_r_to : ∀ (id_r : AllocId) (ba_r : Address) (id_x : AllocId) (ba_x : Address),
      live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr (stackPlace id_x ba_x).ptr) r_ref.ty ⊢@{IProp GF}
      live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr (stackPlace id_x ba_x).ptr) (.Ptr (.Ref .Mutable r_pty.pointee)) := by
    intro _ _ _ _; rw [href_eq]
  have hpts_r_from : ∀ (id_r : AllocId) (ba_r : Address) (id_x : AllocId) (ba_x : Address),
      live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr (stackPlace id_x ba_x).ptr) (.Ptr (.Ref .Mutable r_pty.pointee)) ⊢@{IProp GF}
      live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr (stackPlace id_x ba_x).ptr) r_ref.ty := by
    intro _ _ _ _; rw [href_eq]
  ihave Hpts_r1_eq := (hpts_r_to id_r1 ba_r1 id1 ba1) $$ Hpts_r1
  ihave Hpts_r2_eq := (hpts_r_to id_r2 ba_r2 id2 ba2) $$ Hpts_r2
  iapply (main_largList_two κ0 γt γf TermPost tid th0
    (.ByValue (.Load (.Local ⟨mkName r1⟩))) (.ByValue (.Load (.Local ⟨mkName r2⟩))))
  ihave Hlv1 := main_lval_load_refMut hFuel SemCtxOwnValWf.empty κ0 κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
    th0 fr_end r1 id_r1 ba_r1 r_pty.pointee (Target.ptrSize X86_64) (Target.ptrAlign X86_64)
    id1 ba1 pty ℓ1 v1 hcur0 (href_eq ▸ hwf_ref) hres_pty hpty_lay hpty_pt hv1_no hv1_bot hv1_uc
    (by rw [hpty_pt]; rfl) hv1_adt $$
    Hloc_r1 Hpts_r1_eq Haddr1 Hmut1 Hinb1
  iapply (larg_byValue κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th0 (.Load (.Local ⟨mkName r1⟩)))
  iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
    [HR Htok_d Htok_r2 Hpts_r2_eq Htok_r1 Hfrag1 Hfrag2 Hmut2] Hlv1
  iintro %mv1 %mty1 ⟨⟨%hmv1, %hmty1⟩, Hpts_r1', Hmut1'⟩
  subst hmv1 hmty1
  ihave Hlv2 := main_lval_load_refMut hFuel SemCtxOwnValWf.empty κ0 κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid
    th0 fr_end r2 id_r2 ba_r2 r_pty.pointee (Target.ptrSize X86_64) (Target.ptrAlign X86_64)
    id2 ba2 pty ℓ2 v2 hcur0 (href_eq ▸ hwf_ref) hres_pty hpty_lay hpty_pt hv2_no hv2_bot hv2_uc
    (by rw [hpty_pt]; rfl) hv2_adt $$
    Hloc_r2 Hpts_r2_eq Haddr2 Hmut2 Hinb2
  iapply (larg_byValue κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid th0 (.Load (.Local ⟨mkName r2⟩)))
  iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid) $$
    [HR Htok_d Htok_r2 Htok_r1 Hpts_r1' Hfrag1 Hmut1' Hfrag2] Hlv2
  iintro %mv2 %mty2 ⟨⟨%hmv2, %hmty2⟩, Hpts_r2', Hmut2'⟩
  subst hmv2 hmty2
  have ⟨hba1_inb, hnz1⟩ := main_inbounds_of_alloc_end hpos1 hend1
  have ⟨hba2_inb, hnz2⟩ := main_inbounds_of_alloc_end hpos2 hend2
  have hmk : r_pty.pointee.layout.metaKind = .None := by rw [hpty_pt]; rfl
  have hvv_mk : ∀ (id_x : AllocId) (ba_x : Address),
      0 < ba_x → SpecInt.inBounds (ba_x + sz_p.bytes) .Unsigned (Target.ptrSize X86_64) = true →
      al_p.isAligned ba_x = true →
      ⊢@{IProp GF} val_valid X86_64 pc.env (.Ptr (stackPlace id_x ba_x).ptr) (.Ptr (.Ref .Mutable r_pty.pointee)) := by
    intro id_x ba_x hpos hend hal
    have ⟨hinb, hnz⟩ := main_inbounds_of_alloc_end hpos hend
    unfold val_valid ptr_valid
    dsimp only [stackPlace, PtrType.metaKind, PtrType.safePointee]
    rw [hmk]
    isplitr; · ipureintro; exact hinb
    isplitr; · ipureintro; trivial
    iexists sz_p, al_p; ipureintro
    exact ⟨by rw [hpty_pt]; rfl, by rw [hpty_pt]; rfl, hpty_sz_inb, hnz, hal, hpty_inh⟩
  have hvv1 := hvv_mk id1 ba1 hpos1 hend1 hal1
  have hvv2 := hvv_mk id2 ba2 hpos2 hend2 hal2
  iexists r_unit.ty
  isplitr
  · ipureintro
    refine ⟨hwf_fn_sw, hlsz_fn_sw, by rw [hstd_sw.cc_eq]; rfl, hsw_ret_ty, ?_, ?_, ?_⟩
    · rw [hunit_ty]
      exact checkAbiCompatibility_unitTy
    · simp [hstd_sw.args_eq, swapPolyFun]
    · intro loc cval cty hmem
      simp [hstd_sw.args_eq, swapPolyFun] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨.Ptr (.Ref .Mutable r_pty.pointee), hsw_a1_ty, ?_, by rw [← href_eq]; exact hwf_ref⟩
        unfold checkAbiCompatibility; simp [PtrType.metaKind, hmk]; rfl
      · refine ⟨.Ptr (.Ref .Mutable r_pty.pointee), hsw_a2_ty, ?_, by rw [← href_eq]; exact hwf_ref⟩
        unfold checkAbiCompatibility; simp [PtrType.metaKind, hmk]; rfl
  isplitr
  · unfold listSep; isplitr; · iapply hvv1
    unfold listSep; isplitr; · iapply hvv2
    unfold listSep; itrivial
  isplitl [Hmut1' Hmut2']
  · dsimp only [swapPolySpec]
    rw [hκ_sw_tys]
    iexists ℓ1, ℓ2, v1, v2, (stackPlace id1 ba1), (stackPlace id2 ba2), sz_p, al_p
    isplitr
    · ipureintro
      exact ⟨hI_rty ▸ hpty_po, hI_rty ▸ hpty_nsp, hI_rty ▸ hpty_pt, hℓ_ne, hv1_no, hv1_bot, hv1_uc, hI_rty ▸ hv1_adt, hv2_no, hv2_bot, hv2_uc, hI_rty ▸ hv2_adt⟩
    iunfold loanMutTok at Hmut1'
    icases Hmut1' with ⟨%p1', #Haddr1', Hpl1'⟩
    icases loanAddrTok_agree_wand (GF := GF) $$ Haddr1 Haddr1' with %hp1_eq
    subst hp1_eq
    ihave Hpl1_c := (htrans γt (stackPlace id1 ba1) v1 hv1_nbot hv1_no) $$ Hpl1'
    have hvv1_c : ⊢@{IProp GF} val_valid X86_64 pc.env (.Ptr (stackPlace id1 ba1).ptr) r_ref_c.ty := by
      rw [hsw_ref_eq_c]; exact hvv1
    ihave Hvv1 := hvv1_c
    ihave ⟨Hconc1, Hna1⟩ := main_refMut_arg_facts κ_sw γt refMutTv0Id tv0Id
      (stackPlace id1 ba1) ℓ1 v1 hgp_ref_c hres_ref_c $$ Haddr1 Hpl1_c Hvv1
    iunfold loanMutTok at Hmut2'
    icases Hmut2' with ⟨%p2', #Haddr2', Hpl2'⟩
    icases loanAddrTok_agree_wand (GF := GF) $$ Haddr2 Haddr2' with %hp2_eq
    subst hp2_eq
    ihave Hpl2_c := (htrans γt (stackPlace id2 ba2) v2 hv2_nbot hv2_no) $$ Hpl2'
    have hvv2_c : ⊢@{IProp GF} val_valid X86_64 pc.env (.Ptr (stackPlace id2 ba2).ptr) r_ref_c.ty := by
      rw [hsw_ref_eq_c]; exact hvv2
    ihave Hvv2 := hvv2_c
    ihave ⟨Hconc2, Hna2⟩ := main_refMut_arg_facts κ_sw γt refMutTv0Id tv0Id
      (stackPlace id2 ba2) ℓ2 v2 hgp_ref_c hres_ref_c $$ Haddr2 Hpl2_c Hvv2
    isplitl [Hconc1]; · iexact Hconc1
    isplitl [Hna1]; · iexact Hna1
    isplitl [Hconc2]; · iexact Hconc2
    isplitl [Hna2]; · iexact Hna2
    isplitr; · iexact Haddr1
    isplitr; · iexact Hinb1
    isplitr; · iexact Haddr2
    isplitr; · iexact Hinb2
    ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  · iintro %ret_val %caller_th' %hjump Hpost_sw Hpts_d
    have hjump' : th0.jumpToBlock ⟨mkName nb⟩ = .ret caller_th' := hjump
    dsimp only [th0] at hjump'
    rw [Thread.jumpToBlock_append_singleton] at hjump'
    injection hjump' with hth_c'
    subst hth_c'
    have hpost_sw_rw : ((swapPolySpec pc (SemCtx.empty (GF := GF)) SwapG).spec κ_sw hvalid).Post γt ret_val ⊢@{IProp GF}
        iprop(∃ (ℓx ℓy : Loan) (vx vy : LLBCVal),
          ⌜ret_val = .Tuple [] ∧
            vx.hasOuterLoan = false ∧ vx.hasNoBot = true ∧ vx.hasNoOuterUnsafeCell = true ∧
            (I.resolvedTy.pointee.freeze = true ∨ vx.hasNoOuterAdt = true) ∧
            vy.hasOuterLoan = false ∧ vy.hasNoBot = true ∧ vy.hasNoOuterUnsafeCell = true ∧
            (I.resolvedTy.pointee.freeze = true ∨ vy.hasNoOuterAdt = true)⌝ ∗
          (ℓx ↦mut[κ_sw, γt, tv0Id] vy) ∗
          (ℓy ↦mut[κ_sw, γt, tv0Id] vx) ∗
          SwapG κ_sw γt ℓx ℓy vx vy) := by
      dsimp only [swapPolySpec]; rw [hκ_sw_tys]
    icases hpost_sw_rw $$ Hpost_sw with ⟨%ℓx_o, %ℓy_o, %vx_o, %vy_o, ⟨%hrv, _⟩, Hmut1_o, Hmut2_o, %hsw_g⟩
    rcases hsw_g with ⟨hℓ1_eq, hℓ2_eq, hv1_eq, hv2_eq⟩
    rw [hℓ1_eq, hℓ2_eq, hv1_eq, hv2_eq]
    subst hrv
    ihave Hpts_r1'' := (hpts_r_from id_r1 ba_r1 id1 ba1) $$ Hpts_r1'
    ihave Hpts_r2'' := (hpts_r_from id_r2 ba_r2 id2 ba2) $$ Hpts_r2'
    iapply hk_cont
    iframe HR Htok_d Hpts_d Htok_r2 Hpts_r2'' Htok_r1 Hpts_r1'' Hfrag1 Hfrag2 Hmut1_o Hmut2_o

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Zero-arg non-alias `.Adt` resolution is independent of `fuel' + 1`. -/
private theorem resolvePoly?_adt_zero_pt
    (bundle : PolyBundle) (env : MonoEnv)
    {id : PolyTyId} {declId : Nat} {adt : PolyAdtDecl}
    (fuel1 fuel2 : Nat)
    (hgp : getPolyTy? bundle id = .ok (.Adt declId [] [] []))
    (hadt : findAdt? bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    {r1 : ResolvedTy}
    (hres1 : MiniRust.Poly.resolvePoly? X86_64 bundle env id false (fuel1 + 1) true true = .ok r1) :
    ∃ r2 : ResolvedTy,
      MiniRust.Poly.resolvePoly? X86_64 bundle env id false (fuel2 + 1) false false = .ok r2 ∧
      r2.pointee = r1.pointee := by
  have h0 := hres1
  unfold MiniRust.Poly.resolvePoly? at h0 ⊢
  rw [hgp] at h0 ⊢; dsimp only [bind, Except.bind] at h0 ⊢; rw [hadt] at h0 ⊢
  simp only [List.zipIdx_nil, List.forIn_nil, Pure.pure, Except.pure, List.map_nil,
    normNicheTrees, normDynAssocs, normDynAssocArgKeysList, normRawMarkers, List.all_nil, ↓reduceIte] at h0 ⊢
  cases hkind : adt.kind with
  | Alias inner => exact absurd hkind (hnotAlias inner)
  | Struct _ | Enum _ | Union _ | Opaque =>
    rw [hkind] at h0
    dsimp only [bind, Except.bind] at h0 ⊢
    obtain ⟨hunp, h0⟩ := adeq_if_throw_ok h0
    rw [hunp]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases hlook : bundle.oracle.lookup? declId [] [] [] [] [] [] [] [] [] [] [] with
    | none =>
      rw [hlook] at h0
      dsimp only [bind, Except.bind] at h0
      obtain ⟨_, h0⟩ := adeq_if_throw_ok h0
      dsimp only [forIn, forIn', List.forIn', List.forIn'.loop,
        Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h0
      by_cases hf61 : fuel1 ≥ 61
      · simp only [hf61, ↓reduceIte] at h0
        split at h0 <;> first | exact adeq_err_ne_ok h0 | (split at h0 <;> exact adeq_err_ne_ok h0)
      · simp only [hf61, ↓reduceIte] at h0
        split at h0 <;> exact adeq_err_ne_ok h0
    | some entry =>
      rw [hlook] at h0; dsimp only at h0
      cases hpo : entry.pointeeOnly with
      | true => simp [hpo, throw, throwThe, MonadExceptOf.throw] at h0
      | false =>
        simp only [hpo, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
        cases hpi : entry.pointeeInfo with
        | none => simp [hpi, throw, throwThe, MonadExceptOf.throw] at h0
        | some pi =>
          rw [hpi] at h0
          dsimp only [List.head?] at h0 ⊢
          have hpt : r1.pointee = pi := by
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h0
            split at h0
            · split at h0
              · injection h0 with hr; rw [← hr]
              · all_goals
                  try dsimp only at h0
                  try split at h0
                  all_goals (cases h0 <;> rfl)
            · injection h0 with hr; rw [← hr]
          rw [hpt]
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨_, rfl, rfl⟩

/-- Pure helper unpacking `mainPolyFun` block 1 (`StorageDead 5..1`, `StorageLive 6..10`,
    `Pair(10, 20)`, `Pair(30, 40)`, `&mut 6`, `&mut 7`, `Call swap<Pair>`). -/
private theorem main_bb1_stmts_inst
    {pc : ProgCtx X86_64} {tbl : MonoTables} {monoEnv : MonoEnv} {mainFn : Function}
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl mainPolyFun monoEnv mainFn)
    {r_pair : ResolvedTy}
    (hres_pair : MiniRust.Poly.resolvePoly? X86_64 pc.bundle monoEnv pairId false 64 = .ok r_pair) :
    ∃ (ms0 ms1 ms2 ms3 ms4 ms5 ms6 ms7 ms8 ms9 ms10 ms11 ms12 ms13 : MiniRust.Statement)
      (fnName_sw : FnName) (fn_sw : Function) (mKind1 : BbKind),
      let mTerm1 := Terminator.Call (.Constant (.FnPointer fnName_sw) (.Ptr .FnPtr)) .Rust
        [.ByValue (.Load (.Local ⟨mkName 8⟩)), .ByValue (.Load (.Local ⟨mkName 9⟩))]
        (.Local ⟨mkName 10⟩) (some ⟨mkName 2⟩) none
      mainFn.blocks.get ⟨mkName 1⟩ =
        some ⟨[ms0, ms1, ms2, ms3, ms4, ms5, ms6, ms7, ms8, ms9, ms10, ms11, ms12, ms13], mTerm1, mKind1⟩ ∧
      tbl.fnOfKey { funId := swapFunId, env := { tyArgs := [r_pair], constArgs := [], traitArgs := [] } } = some fnName_sw ∧
      pc.env.prog.functions.get fnName_sw = some fn_sw ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageDead 5) ms0 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageDead 4) ms1 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageDead 3) ms2 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageDead 2) ms3 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageDead 1) ms4 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageLive 6) ms5 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv
        (.Assign (.Local 6) (.Tuple [.Constant (.Int 10 scU32Int) u32Id, .Constant (.Int 20 scU32Int) u32Id] pairId)) ms6 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageLive 7) ms7 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv
        (.Assign (.Local 7) (.Tuple [.Constant (.Int 30 scU32Int) u32Id, .Constant (.Int 40 scU32Int) u32Id] pairId)) ms8 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageLive 8) ms9 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.Assign (.Local 8) (.AddrOf (.Local 6) refMutPairId)) ms10 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageLive 9) ms11 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.Assign (.Local 9) (.AddrOf (.Local 7) refMutPairId)) ms12 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageLive 10) ms13 ∧
      TermInst X86_64 pc.bundle pc.env.prog tbl monoEnv
        (.Call (.Fun { funId := swapFunId, typeArgs := [pairId], constArgs := [], traitRefs := [] })
          .Rust [.ByValue (.Load (.Local 8)), .ByValue (.Load (.Local 9))] (.Local 10) (some 2) none) mTerm1 := by
  let pbb1 : PolyBasicBlock := {
    statements := [
      .StorageDead 5, .StorageDead 4, .StorageDead 3, .StorageDead 2, .StorageDead 1,
      .StorageLive 6,
      .Assign (.Local 6) (.Tuple [.Constant (.Int 10 scU32Int) u32Id, .Constant (.Int 20 scU32Int) u32Id] pairId),
      .StorageLive 7,
      .Assign (.Local 7) (.Tuple [.Constant (.Int 30 scU32Int) u32Id, .Constant (.Int 40 scU32Int) u32Id] pairId),
      .StorageLive 8,
      .Assign (.Local 8) (.AddrOf (.Local 6) refMutPairId),
      .StorageLive 9,
      .Assign (.Local 9) (.AddrOf (.Local 7) refMutPairId),
      .StorageLive 10
    ]
    terminator := .Call (.Fun { funId := swapFunId, typeArgs := [pairId], constArgs := [], traitRefs := [] })
      .Rust [.ByValue (.Load (.Local 8)), .ByValue (.Load (.Local 9))] (.Local 10) (some 2) none
    kind := .Regular
  }
  obtain ⟨mbb1, hmbb1_get, hbi1⟩ := hstd.blocks_ok 1 pbb1 (by simp [mainPolyFun, pbb1])
  rcases mbb1 with ⟨mStmts1, mTerm1, mKind1⟩
  rcases hbi1 with ⟨hstmts1, hterm1, _hkind1⟩
  have hstmts1' := StmtListInst.to_listRel_of_no_local_nonEntry_validate hstmts1 (by simp [pbb1])
  rcases hstmts1' with _ | ⟨hst0, hstmts1'⟩; rcases hstmts1' with _ | ⟨hst1, hstmts1'⟩
  rcases hstmts1' with _ | ⟨hst2, hstmts1'⟩; rcases hstmts1' with _ | ⟨hst3, hstmts1'⟩
  rcases hstmts1' with _ | ⟨hst4, hstmts1'⟩; rcases hstmts1' with _ | ⟨hst5, hstmts1'⟩
  rcases hstmts1' with _ | ⟨hst6, hstmts1'⟩; rcases hstmts1' with _ | ⟨hst7, hstmts1'⟩
  rcases hstmts1' with _ | ⟨hst8, hstmts1'⟩; rcases hstmts1' with _ | ⟨hst9, hstmts1'⟩
  rcases hstmts1' with _ | ⟨hst10, hstmts1'⟩; rcases hstmts1' with _ | ⟨hst11, hstmts1'⟩
  rcases hstmts1' with _ | ⟨hst12, hstmts1'⟩; rcases hstmts1' with _ | ⟨hst13, hstmts1'⟩
  cases hstmts1'
  rename_i ms0 ms1 ms2 ms3 ms4 ms5 ms6 ms7 ms8 ms9 ms10 ms11 ms12 ms13
  have hterm1_cp := hterm1
  obtain ⟨fnName_sw, fn_sw, mArgs, mRet, hmTerm1, hkey_sw, hfn_sw, hargs, hret⟩ :=
    main_termInst_call_oneArgFun hres_pair (fun _ _ h => by cases h) hterm1
  subst hmTerm1
  rcases hargs with _ | ⟨ha0, hargs⟩
  rcases hargs with _ | ⟨ha1, hargs⟩
  cases hargs
  cases ha0 with | byValue _ _ hv0 => cases hv0 with | load _ _ hp0 => cases hp0 with | «local» =>
  cases ha1 with | byValue _ _ hv1 => cases hv1 with | load _ _ hp1 => cases hp1 with | «local» =>
  cases hret with | «local» =>
  exact ⟨ms0, ms1, ms2, ms3, ms4, ms5, ms6, ms7, ms8, ms9, ms10, ms11, ms12, ms13,
    fnName_sw, fn_sw, mKind1, hmbb1_get, hkey_sw, hfn_sw,
    hst0, hst1, hst2, hst3, hst4, hst5, hst6, hst7, hst8, hst9, hst10, hst11, hst12, hst13, hterm1_cp⟩

/-- Verified Block 1 of `mainPolyFun`: unpack `ℓ2, ℓ1`, `StorageDead 5..1`, allocate & initialize
    `Pair(10, 20)` and `Pair(30, 40)`, create `&mut` refs `8, 9`, call `swap<Pair>` via `swap_inst_pair`,
    and jump to Block 2 (`main_block2_wp`). -/
private theorem main_block1_wp
    {pc : ProgCtx X86_64} {tbl : MonoTables}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (hwide : Target.WidePtrWf X86_64)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hInit : pc.env.prog.InitOk X86_64 = true)
    (κ0 κ_unit : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF)))
    (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (caller_fr fr1 : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
    (mainFn : Function)
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl mainPolyFun κ0.monoEnv mainFn)
    (harg_nil : κ0.tyArgs = []) (hc_nil : κ0.constArgs = []) (htr_nil : κ0.traitArgs = [])
    (hinst_swap : ∀ (κ : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF))) (fnName : FnName) (func : Function),
      EnvDynKeysNorm κ.monoEnv →
      tbl.fnOfKey { funId := swapFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl swapPolyFun κ.monoEnv func)
    (hinst_opt : ∀ (κ : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF))) (fnName : FnName) (func : Function),
      EnvDynKeysNorm κ.monoEnv →
      tbl.fnOfKey { funId := matchOptFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl matchOptPolyFun κ.monoEnv func)
    (hfn_ptrs : ∀ {fnName func}, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hfr1_fn : fr1.func = mainFn)
    (hfr1_pop : fr1.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hfr1_blk : fr1.next_block = ⟨mkName 1⟩)
    (hfr1_stmt : fr1.next_stmt = 0)
    (locals0 : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hloc0_entries : locals0.entries = [(⟨mkName 0⟩, ret_ptr)])
    (id0 : AllocId) (sz0 : Size) (al0 : Align)
    (hret_prov : ret_ptr.provenance = some (id0, ()))
    (hret_pos : 0 < ret_ptr.addr) (hret_al : al0.isAligned ret_ptr.addr = true)
    (id1 id2 id3 id4 id5 : AllocId) (ba1 ba2 ba3 ba4 ba5 : Address)
    {r_unit r_ref_unit : ResolvedTy}
    {sz_ref_unit : Size} {al_ref_unit : Align}
    (hres_unit : κ0.resolvePoly? unitId false 64 = .ok r_unit)
    (hunit_ty : r_unit.ty = MiniRust.unitTy)
    (hunit_lay : r_unit.ty.layout? X86_64 = some (.Sized sz0 al0))
    (hres_unit_c : ∃ rc, κ_unit.resolvePoly? tv0Id false 64 = .ok rc ∧ rc.ty = r_unit.ty ∧
      rc.pointee.layout.isSized = true ∧ rc.pointee.freeze = r_unit.pointee.freeze)
    (hres_ref_unit : κ0.resolvePoly? refMutUnitId false 64 = .ok r_ref_unit)
    (href_unit_lay : r_ref_unit.ty.layout? X86_64 = some (.Sized sz_ref_unit al_ref_unit))
    (hfr1_locs : fr1.locals =
      ((((locals0.insertOnly ⟨mkName 1⟩ { addr := ba1, provenance := some (id1, ()) }).insertOnly
        ⟨mkName 2⟩ { addr := ba2, provenance := some (id2, ()) }).insertOnly
        ⟨mkName 3⟩ { addr := ba3, provenance := some (id3, ()) }).insertOnly
        ⟨mkName 4⟩ { addr := ba4, provenance := some (id4, ()) }).insertOnly
        ⟨mkName 5⟩ { addr := ba5, provenance := some (id5, ()) })
    (ℓ1 ℓ2 : Loan) (v1_a v2_a : LLBCVal)
    (hv1_no : v1_a.hasOuterLoan = false) (hv1_bot : v1_a.hasNoBot = true) (hv1_uc : v1_a.hasNoOuterUnsafeCell = true)
    (hv2_no : v2_a.hasOuterLoan = false) (hv2_bot : v2_a.hasNoBot = true) (hv2_uc : v2_a.hasNoOuterUnsafeCell = true)
    (hv1_adt : r_unit.pointee.freeze = true ∨ v1_a.hasNoOuterAdt = true)
    (hv2_adt : r_unit.pointee.freeze = true ∨ v2_a.hasNoOuterAdt = true) :
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 ∗
    live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
    live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
    stackSlotTok X86_64 id5 .Stack ba5 sz0 al0 ∗
    live_place_pts X86_64 pc.env (stackPlace id5 ba5) (.own 1) (.Tuple []) r_unit.ty ∗
    stackSlotTok X86_64 id4 .Stack ba4 sz_ref_unit al_ref_unit ∗
    live_place_pts X86_64 pc.env (stackPlace id4 ba4) (.own 1) (.Ptr (stackPlace id2 ba2).ptr) r_ref_unit.ty ∗
    stackSlotTok X86_64 id3 .Stack ba3 sz_ref_unit al_ref_unit ∗
    live_place_pts X86_64 pc.env (stackPlace id3 ba3) (.own 1) (.Ptr (stackPlace id1 ba1).ptr) r_ref_unit.ty ∗
    locOwn (GF := GF) γf (.alloc id2) unitId (.loanMut ℓ2) ∗
    alloc_info (T := X86_64) id2 .Stack ba2 sz0 al0 ∗
    (ℓ2 ↦mut[κ_unit, γt, tv0Id] v2_a) ∗
    locOwn (GF := GF) γf (.alloc id1) unitId (.loanMut ℓ1) ∗
    alloc_info (T := X86_64) id1 .Stack ba1 sz0 al0 ∗
    (ℓ1 ↦mut[κ_unit, γt, tv0Id] v1_a) ∗
    (∀ (ret_val : MrValue) (caller_th' : Thread (BasicMem X86_64)),
      ⌜({ stack := callers ++ [caller_fr], state := ThreadState.Enabled, unwind_payloads := up } :
          Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
      mainSpec.Post γt ret_val -∗
      NaPool γt F -∗
      live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val r_unit.ty -∗
      threadWP pc.env TermPost tid caller_th') ⊢@{IProp GF}
      LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr, fr1], state := .Enabled, unwind_payloads := up } := by
  obtain ⟨r_pair, hres_pair, hmfn_6⟩ := hstd.locals_ok 6 pairId (by simp [mainPolyFun])
  obtain ⟨sz_pair, al_pair, hpair_wf, hpair_lay, hpair_pt, hpair_inh, hpair_sz_inb⟩ :=
    main_pair_wf_and_inhabited hpoly hadts κ0 hres_pair
  have hpair_po : r_pair.isPointeeOnly = false :=
    resolvePoly?_not_pointeeOnly 64 κ0.monoEnv pairId r_pair hres_pair
  obtain ⟨_, _, _, _, _, _, hpair_nsp⟩ := resolvePoly?_pair_inv hpoly hadts κ0 hres_pair
  have hgp_pair : getPolyTy? pc.bundle pairId = .ok (.Adt pairDeclId [] [] []) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hadt_pair : findAdt? pc.bundle pairDeclId = .ok pairAdtDecl := by
    rw [findAdt?_eq_of_eq hadts]; rfl
  have hgp_ref_pair : getPolyTy? pc.bundle refMutPairId = .ok (.Ref .Mutable pairId) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  obtain ⟨r_pair63, hres_pair_63, hpair63_pt⟩ :=
    resolvePoly?_adt_zero_pt pc.bundle κ0.monoEnv 63 62 hgp_pair hadt_pair
      (fun inner h => by simp [pairAdtDecl] at h) hres_pair
  obtain ⟨r_ref_pair, hres_ref_pair, hpair_ref_eq, _hpair_ref_pt⟩ :=
    main_resolve_refMut κ0 hgp_ref_pair hres_pair_63 (hpair63_pt ▸ hpair_pt)
  rw [hpair63_pt] at hpair_ref_eq
  have href_pair_lay : r_ref_pair.ty.layout? X86_64 =
      some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)) := by
    have hmk : r_pair.pointee.layout.metaKind = .None := by rw [hpair_pt]; rfl
    rw [hpair_ref_eq]
    simp [Ty.layout?, PtrType.metaKind, hmk]
  have hwf_ref_pair : r_ref_pair.ty.Wf X86_64 pc.env.prog := κ0.resolvePoly?_ty_wf hres_ref_pair
  have hwf_unit : r_unit.ty.Wf X86_64 pc.env.prog := κ0.resolvePoly?_ty_wf hres_unit
  obtain ⟨ms0, ms1, ms2, ms3, ms4, ms5, ms6, ms7, ms8, ms9, ms10, ms11, ms12, ms13,
      fnName_sw, fn_sw, mKind1, hmbb1_get, hkey_sw, hfn_sw,
      hst0, hst1, hst2, hst3, hst4, hst5, hst6, hst7, hst8, hst9, hst10, hst11, hst12, hst13, hterm1⟩ :=
    main_bb1_stmts_inst hstd hres_pair
  let mbb1' : BasicBlock :=
    ⟨[ms0, ms1, ms2, ms3, ms4, ms5, ms6, ms7, ms8, ms9, ms10, ms11, ms12, ms13],
      .Call (.Constant (.FnPointer fnName_sw) (.Ptr .FnPtr)) .Rust
        [.ByValue (.Load (.Local ⟨mkName 8⟩)), .ByValue (.Load (.Local ⟨mkName 9⟩))]
        (.Local ⟨mkName 10⟩) (some ⟨mkName 2⟩) none, mKind1⟩
  have hfr1_bb : fr1.func.blocks.get fr1.next_block = some mbb1' := by
    rw [hfr1_fn, hfr1_blk]; exact hmbb1_get
  obtain ⟨fnPtr_sw, hfnptr_sw⟩ := hfn_ptrs hfn_sw
  obtain ⟨r_1, hres_1, hmfn_1⟩ := hstd.locals_ok 1 unitId (by simp [mainPolyFun])
  have hr1_eq : r_1 = r_unit := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_1 := hres_1
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
    rw [h1] at h0; cases h0; rfl
  rw [hr1_eq] at hmfn_1
  obtain ⟨r_2, hres_2, hmfn_2⟩ := hstd.locals_ok 2 unitId (by simp [mainPolyFun])
  have hr2_eq : r_2 = r_unit := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_2 := hres_2
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
    rw [h1] at h0; cases h0; rfl
  rw [hr2_eq] at hmfn_2
  obtain ⟨r_3, hres_3, hmfn_3⟩ := hstd.locals_ok 3 refMutUnitId (by simp [mainPolyFun])
  have hr3_eq : r_3 = r_ref_unit := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutUnitId false 64 = .ok r_3 := hres_3
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutUnitId false 64 = .ok r_ref_unit := hres_ref_unit
    rw [h1] at h0; cases h0; rfl
  rw [hr3_eq] at hmfn_3
  obtain ⟨r_4, hres_4, hmfn_4⟩ := hstd.locals_ok 4 refMutUnitId (by simp [mainPolyFun])
  have hr4_eq : r_4 = r_ref_unit := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutUnitId false 64 = .ok r_4 := hres_4
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutUnitId false 64 = .ok r_ref_unit := hres_ref_unit
    rw [h1] at h0; cases h0; rfl
  rw [hr4_eq] at hmfn_4
  obtain ⟨r_5, hres_5, hmfn_5⟩ := hstd.locals_ok 5 unitId (by simp [mainPolyFun])
  have hr5_eq : r_5 = r_unit := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_5 := hres_5
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
    rw [h1] at h0; cases h0; rfl
  rw [hr5_eq] at hmfn_5
  obtain ⟨r_7, hres_7, hmfn_7⟩ := hstd.locals_ok 7 pairId (by simp [mainPolyFun])
  have hr7_eq : r_7 = r_pair := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv pairId false 64 = .ok r_7 := hres_7
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv pairId false 64 = .ok r_pair := hres_pair
    rw [h1] at h0; cases h0; rfl
  rw [hr7_eq] at hmfn_7
  obtain ⟨r_8, hres_8, hmfn_8⟩ := hstd.locals_ok 8 refMutPairId (by simp [mainPolyFun])
  have hr8_eq : r_8 = r_ref_pair := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutPairId false 64 = .ok r_8 := hres_8
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutPairId false 64 = _ := hres_ref_pair
    rw [h1] at h0; cases h0; rfl
  rw [hr8_eq] at hmfn_8
  obtain ⟨r_9, hres_9, hmfn_9⟩ := hstd.locals_ok 9 refMutPairId (by simp [mainPolyFun])
  have hr9_eq : r_9 = r_ref_pair := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutPairId false 64 = .ok r_9 := hres_9
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutPairId false 64 = _ := hres_ref_pair
    rw [h1] at h0; cases h0; rfl
  rw [hr9_eq] at hmfn_9
  obtain ⟨r_10, hres_10, hmfn_10⟩ := hstd.locals_ok 10 unitId (by simp [mainPolyFun])
  have hr10_eq : r_10 = r_unit := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_10 := hres_10
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
    rw [h1] at h0; cases h0; rfl
  rw [hr10_eq] at hmfn_10
  -- Removal identities for StorageDead 5..1
  let ptr1 : ThinPointer (BasicProvenance Unit) := { addr := ba1, provenance := some (id1, ()) }
  let ptr2 : ThinPointer (BasicProvenance Unit) := { addr := ba2, provenance := some (id2, ()) }
  let ptr3 : ThinPointer (BasicProvenance Unit) := { addr := ba3, provenance := some (id3, ()) }
  let ptr4 : ThinPointer (BasicProvenance Unit) := { addr := ba4, provenance := some (id4, ()) }
  let ptr5 : ThinPointer (BasicProvenance Unit) := { addr := ba5, provenance := some (id5, ()) }
  let locs1 := locals0.insertOnly ⟨mkName 1⟩ ptr1
  let locs2 := locs1.insertOnly ⟨mkName 2⟩ ptr2
  let locs3 := locs2.insertOnly ⟨mkName 3⟩ ptr3
  let locs4 := locs3.insertOnly ⟨mkName 4⟩ ptr4
  have hnot0 : ∀ (k : Nat), (⟨mkName k⟩ : LocalName) ≠ ⟨mkName 0⟩ → ∀ p ∈ locals0.entries, p.1 ≠ ⟨mkName k⟩ :=
    fun k hne p hp => by rw [hloc0_entries, List.mem_singleton] at hp; subst hp; exact hne.symm
  have hnot2 : ∀ p ∈ locs1.entries, p.1 ≠ ⟨mkName 2⟩ :=
    main_specMap_not_mem_insertOnly locals0 ⟨mkName 1⟩ ⟨mkName 2⟩ ptr1 (by simp [mkName]) (hnot0 2 (by decide))
  have hnot3 : ∀ p ∈ locs2.entries, p.1 ≠ ⟨mkName 3⟩ :=
    main_specMap_not_mem_insertOnly locs1 ⟨mkName 2⟩ ⟨mkName 3⟩ ptr2 (by simp [mkName])
      (main_specMap_not_mem_insertOnly locals0 ⟨mkName 1⟩ ⟨mkName 3⟩ ptr1 (by simp [mkName]) (hnot0 3 (by decide)))
  have hnot4 : ∀ p ∈ locs3.entries, p.1 ≠ ⟨mkName 4⟩ :=
    main_specMap_not_mem_insertOnly locs2 ⟨mkName 3⟩ ⟨mkName 4⟩ ptr3 (by simp [mkName])
      (main_specMap_not_mem_insertOnly locs1 ⟨mkName 2⟩ ⟨mkName 4⟩ ptr2 (by simp [mkName])
        (main_specMap_not_mem_insertOnly locals0 ⟨mkName 1⟩ ⟨mkName 4⟩ ptr1 (by simp [mkName]) (hnot0 4 (by decide))))
  have hnot5 : ∀ p ∈ locs4.entries, p.1 ≠ ⟨mkName 5⟩ :=
    main_specMap_not_mem_insertOnly locs3 ⟨mkName 4⟩ ⟨mkName 5⟩ ptr4 (by simp [mkName])
      (main_specMap_not_mem_insertOnly locs2 ⟨mkName 3⟩ ⟨mkName 5⟩ ptr3 (by simp [mkName])
        (main_specMap_not_mem_insertOnly locs1 ⟨mkName 2⟩ ⟨mkName 5⟩ ptr2 (by simp [mkName])
          (main_specMap_not_mem_insertOnly locals0 ⟨mkName 1⟩ ⟨mkName 5⟩ ptr1 (by simp [mkName]) (hnot0 5 (by decide)))))
  have hrem5 : fr1.locals.remove ⟨mkName 5⟩ = (some ptr5, locs4) := by
    rw [hfr1_locs]; exact main_specMap_remove_insertOnly_of_not_mem locs4 ⟨mkName 5⟩ ptr5 hnot5
  have hrem4 : locs4.remove ⟨mkName 4⟩ = (some ptr4, locs3) :=
    main_specMap_remove_insertOnly_of_not_mem locs3 ⟨mkName 4⟩ ptr4 hnot4
  have hrem3 : locs3.remove ⟨mkName 3⟩ = (some ptr3, locs2) :=
    main_specMap_remove_insertOnly_of_not_mem locs2 ⟨mkName 3⟩ ptr3 hnot3
  have hrem2 : locs2.remove ⟨mkName 2⟩ = (some ptr2, locs1) :=
    main_specMap_remove_insertOnly_of_not_mem locs1 ⟨mkName 2⟩ ptr2 hnot2
  have hrem1 : locs1.remove ⟨mkName 1⟩ = (some ptr1, locals0) :=
    main_specMap_remove_insertOnly_of_not_mem locals0 ⟨mkName 1⟩ ptr1 (hnot0 1 (by decide))
  iintro ⟨Htok0, Hpts0_u, Hcaller_u, Htok5, Hpts5, Htok4, Hpts4, Htok3, Hpts3,
    Hfrag2, #Hinfo2, Hmut2, Hfrag1, #Hinfo1, Hmut1, Hpost_ret⟩
  have hres_unit_c2 : ∃ rc, κ_unit.resolvePoly? tv0Id false 64 = .ok rc ∧ rc.ty = r_unit.ty ∧
      rc.pointee.layout.isSized = true ∧ (rc.pointee.freeze = true ∨ v2_a.hasNoOuterAdt = true) := by
    obtain ⟨rc, hrc, hrc_ty, hrc_sz, hrc_fr⟩ := hres_unit_c
    exact ⟨rc, hrc, hrc_ty, hrc_sz, hrc_fr ▸ hv2_adt⟩
  have hres_unit_c1 : ∃ rc, κ_unit.resolvePoly? tv0Id false 64 = .ok rc ∧ rc.ty = r_unit.ty ∧
      rc.pointee.layout.isSized = true ∧ (rc.pointee.freeze = true ∨ v1_a.hasNoOuterAdt = true) := by
    obtain ⟨rc, hrc, hrc_ty, hrc_sz, hrc_fr⟩ := hres_unit_c
    exact ⟨rc, hrc, hrc_ty, hrc_sz, hrc_fr ▸ hv1_adt⟩
  ihave Hup2 := main_lupd_unpack_loanMut hFuel SemCtxOwnValWf.empty κ0 κ_unit γt γf id2 ba2 unitId tv0Id ℓ2 v2_a
    hres_unit hunit_lay hres_unit_c2 hv2_no hv2_bot hv2_uc $$ [Hfrag2 Hmut2]
  · isplitr; · iexact Hinfo2
    iframe Hfrag2 Hmut2
  iapply (LCfgWP_lupd κ0 γt γf TermPost tid) $$ [Hup2]
  · iexact Hup2
  iintro ⟨Htok2, %mv2, Hpts2⟩
  ihave Hup1 := main_lupd_unpack_loanMut hFuel SemCtxOwnValWf.empty κ0 κ_unit γt γf id1 ba1 unitId tv0Id ℓ1 v1_a
    hres_unit hunit_lay hres_unit_c1 hv1_no hv1_bot hv1_uc $$ [Hfrag1 Hmut1]
  · isplitr; · iexact Hinfo1
    iframe Hfrag1 Hmut1
  iapply (LCfgWP_lupd κ0 γt γf TermPost tid) $$ [Hup1]
  · iexact Hup1
  iintro ⟨Htok1, %mv1, Hpts1⟩
  let fr1_1 : StackFrame (BasicMem X86_64) := { fr1 with locals := locs4, next_stmt := fr1.next_stmt + 1 }
  let fr1_2 : StackFrame (BasicMem X86_64) := { fr1_1 with locals := locs3, next_stmt := fr1_1.next_stmt + 1 }
  let fr1_3 : StackFrame (BasicMem X86_64) := { fr1_2 with locals := locs2, next_stmt := fr1_2.next_stmt + 1 }
  let fr1_4 : StackFrame (BasicMem X86_64) := { fr1_3 with locals := locs1, next_stmt := fr1_3.next_stmt + 1 }
  let fr1_5 : StackFrame (BasicMem X86_64) := { fr1_4 with locals := locals0, next_stmt := fr1_4.next_stmt + 1 }
  let fr1_end_fn : AllocId → AllocId → AllocId → AllocId → AllocId →
      Address → Address → Address → Address → Address → StackFrame (BasicMem X86_64) :=
    fun id6 id7 id8 id9 id10 ba6 ba7 ba8 ba9 ba10 =>
      { fr1_5 with
        locals := ((((locals0.insertOnly ⟨mkName 6⟩ { addr := ba6, provenance := some (id6, ()) }).insertOnly
          ⟨mkName 7⟩ { addr := ba7, provenance := some (id7, ()) }).insertOnly
          ⟨mkName 8⟩ { addr := ba8, provenance := some (id8, ()) }).insertOnly
          ⟨mkName 9⟩ { addr := ba9, provenance := some (id9, ()) }).insertOnly
          ⟨mkName 10⟩ { addr := ba10, provenance := some (id10, ()) },
        next_stmt := fr1_5.next_stmt + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 }
  let th1_end_fn : AllocId → AllocId → AllocId → AllocId → AllocId →
      Address → Address → Address → Address → Address → Thread (BasicMem X86_64) :=
    fun id6 id7 id8 id9 id10 ba6 ba7 ba8 ba9 ba10 =>
      { stack := callers ++ [caller_fr, fr1_end_fn id6 id7 id8 id9 id10 ba6 ba7 ba8 ba9 ba10],
        state := .Enabled, unwind_payloads := up }
  let TermCont : Thread (BasicMem X86_64) → IProp GF := fun th =>
    iprop(∃ (id6 id7 id8 id9 id10 : AllocId) (ba6 ba7 ba8 ba9 ba10 : Address) (ℓ6 ℓ7 : Loan),
      ⌜0 < ba6 ∧ al_pair.isAligned ba6 = true ∧
        SpecInt.inBounds (ba6 + sz_pair.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
        0 < ba7 ∧ al_pair.isAligned ba7 = true ∧
        SpecInt.inBounds (ba7 + sz_pair.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
        0 < ba8 ∧ 0 < ba9 ∧ 0 < ba10 ∧
        th = th1_end_fn id6 id7 id8 id9 id10 ba6 ba7 ba8 ba9 ba10⌝ ∗
      stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 ∗
      live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
      stackSlotTok X86_64 id10 .Stack ba10 sz0 al0 ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id10 ba10) (.own 1) r_unit.ty ∗
      stackSlotTok X86_64 id9 .Stack ba9 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
      live_place_pts X86_64 pc.env (stackPlace id9 ba9) (.own 1) (.Ptr (stackPlace id7 ba7).ptr) r_ref_pair.ty ∗
      stackSlotTok X86_64 id8 .Stack ba8 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
      live_place_pts X86_64 pc.env (stackPlace id8 ba8) (.own 1) (.Ptr (stackPlace id6 ba6).ptr) r_ref_pair.ty ∗
      locOwn (GF := GF) γf (.alloc id6) pairId (.loanMut ℓ6) ∗
      alloc_info (T := X86_64) id6 .Stack ba6 sz_pair al_pair ∗
      (ℓ6 ↦addr stackPlace id6 ba6) ∗
      (ℓ6 ↦mut[κ0, γt, pairId] (.tuple [.int 10, .int 20])) ∗
      live_place_inbounds X86_64 (stackPlace id6 ba6) sz_pair ∗
      locOwn (GF := GF) γf (.alloc id7) pairId (.loanMut ℓ7) ∗
      alloc_info (T := X86_64) id7 .Stack ba7 sz_pair al_pair ∗
      (ℓ7 ↦addr stackPlace id7 ba7) ∗
      (ℓ7 ↦mut[κ0, γt, pairId] (.tuple [.int 30, .int 40])) ∗
      live_place_inbounds X86_64 (stackPlace id7 ba7) sz_pair ∗
      (∀ (ret_val : MrValue) (caller_th' : Thread (BasicMem X86_64)),
        ⌜({ stack := callers ++ [caller_fr], state := ThreadState.Enabled, unwind_payloads := up } :
            Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        mainSpec.Post γt ret_val -∗
        NaPool γt F -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val r_unit.ty -∗
        threadWP pc.env TermPost tid caller_th'))
  have hret_term : ∀ callers' fr' up',
      fr'.func.blocks.get fr'.next_block = some mbb1' →
      (fr'.next_stmt == mbb1'.statements.len) = true →
      TermCont { stack := callers' ++ [fr'], state := .Enabled, unwind_payloads := up' } ⊢@{IProp GF}
        LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := callers' ++ [fr'], state := .Enabled, unwind_payloads := up' } := by
    intro callers' fr' up' hbb' hlen'
    iintro ⟨%id6, %id7, %id8, %id9, %id10, %ba6, %ba7, %ba8, %ba9, %ba10, %ℓ6, %ℓ7,
      ⟨%hpos6, %hal6, %hend6, %hpos7, %hal7, %hend7, %hpos8, %hpos9, %hpos10, %hth_eq⟩,
      Htok0', Hpts0_u', Hcaller_u', Htok10', Hpts10_u', Htok9', Hpts9', Htok8', Hpts8',
      Hfrag6'', #Hinfo6', #Haddr6', Hmut6', #Hinb6', Hfrag7'', #Hinfo7', #Haddr7', Hmut7', #Hinb7', Hpost_ret'⟩
    have hstk_eq := congrArg Thread.stack hth_eq
    have hup_eq := congrArg Thread.unwind_payloads hth_eq
    dsimp only at hstk_eq hup_eq
    let fr1_end : StackFrame (BasicMem X86_64) := fr1_end_fn id6 id7 id8 id9 id10 ba6 ba7 ba8 ba9 ba10
    have hcons : callers' = callers ++ [caller_fr] ∧ fr' = fr1_end := by
      have hrev := congrArg List.reverse hstk_eq
      dsimp only [th1_end_fn] at hrev
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at hrev
      injection hrev with h1 h2
      exact ⟨by simpa [List.reverse_append] using congrArg List.reverse h2, h1⟩
    rcases hcons with ⟨rfl, rfl⟩
    rw [hup_eq]
    rw [show callers ++ [caller_fr] ++ [fr1_end] = (callers ++ [caller_fr]) ++ [fr1_end] from rfl]
    have hfr1_end_fn : fr1_end.func = mainFn := by
      dsimp [fr1_end, fr1_end_fn, fr1_5, fr1_4, fr1_3, fr1_2, fr1_1]; exact hfr1_fn
    have hfr1_end_pop : fr1_end.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr := by
      dsimp [fr1_end, fr1_end_fn, fr1_5, fr1_4, fr1_3, fr1_2, fr1_1]; exact hfr1_pop
    have hfr1_end_bb : fr1_end.func.blocks.get fr1_end.next_block = some mbb1' := by
      simpa [fr1_end, fr1_end_fn, fr1_5, fr1_4, fr1_3, fr1_2, fr1_1, mbb1'] using hfr1_bb
    let ptr6_e : ThinPointer (BasicProvenance Unit) := { addr := ba6, provenance := some (id6, ()) }
    let ptr7_e : ThinPointer (BasicProvenance Unit) := { addr := ba7, provenance := some (id7, ()) }
    let ptr8_e : ThinPointer (BasicProvenance Unit) := { addr := ba8, provenance := some (id8, ()) }
    let ptr9_e : ThinPointer (BasicProvenance Unit) := { addr := ba9, provenance := some (id9, ()) }
    let ptr10_e : ThinPointer (BasicProvenance Unit) := { addr := ba10, provenance := some (id10, ()) }
    let locs6_e := locals0.insertOnly ⟨mkName 6⟩ ptr6_e
    let locs7_e := locs6_e.insertOnly ⟨mkName 7⟩ ptr7_e
    let locs8_e := locs7_e.insertOnly ⟨mkName 8⟩ ptr8_e
    let locs9_e := locs8_e.insertOnly ⟨mkName 9⟩ ptr9_e
    have hfr1_end_locs : fr1_end.locals = locs9_e.insertOnly ⟨mkName 10⟩ ptr10_e := rfl
    have hget8_end : fr1_end.locals.get ⟨mkName 8⟩ = some ptr8_e := by
      rw [hfr1_end_locs]
      exact (main_specMap_get_insertOnly_ne locs9_e ⟨mkName 10⟩ ⟨mkName 8⟩ ptr10_e (by decide)).trans
        ((main_specMap_get_insertOnly_ne locs8_e ⟨mkName 9⟩ ⟨mkName 8⟩ ptr9_e (by decide)).trans
          (main_specMap_get_insertOnly_eq locs7_e ⟨mkName 8⟩ ptr8_e))
    have hget9_end : fr1_end.locals.get ⟨mkName 9⟩ = some ptr9_e := by
      rw [hfr1_end_locs]
      exact (main_specMap_get_insertOnly_ne locs9_e ⟨mkName 10⟩ ⟨mkName 9⟩ ptr10_e (by decide)).trans
        (main_specMap_get_insertOnly_eq locs8_e ⟨mkName 9⟩ ptr9_e)
    have hget10_end : fr1_end.locals.get ⟨mkName 10⟩ = some ptr10_e := by
      rw [hfr1_end_locs]
      exact main_specMap_get_insertOnly_eq locs9_e ⟨mkName 10⟩ ptr10_e
    let SwapG1 : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF)) → LLBCThreadId → Loan → Loan → LLBCVal → LLBCVal → IProp GF :=
      fun _ _ ℓx ℓy vx vy => iprop(⌜ℓx = ℓ6 ∧ ℓy = ℓ7 ∧ vx = .tuple [.int 10, .int 20] ∧ vy = .tuple [.int 30, .int 40]⌝)
    let OptG1 : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF)) → LLBCThreadId → Loan → LLBCVal → IProp GF :=
      fun _ _ _ _ => iprop(True)
    have hsh_pair : ShareablePoly κ0 pairId := pairId_shareable hpoly hadts κ0
    have hresList_pair : [pairId].mapM (fun pty => κ0.resolvePoly? pty false 64) = .ok [r_pair] := by
      simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, Pure.pure, Except.pure]
      have hr : κ0.resolvePoly? pairId false 64 = .ok r_pair := hres_pair
      rw [hr]
    have hshList_pair : ∀ pty ∈ [pairId], ShareablePoly κ0 pty := fun pty hp => by
      simp only [List.mem_singleton] at hp; subst hp; exact hsh_pair
    let κ_sw := buildCalleeInstCtx hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty κ0
      [pairId] [r_pair] hresList_pair hshList_pair [] []
    have hκ_sw_mono : κ_sw.monoEnv = { tyArgs := [r_pair], constArgs := [], traitArgs := [] } := by
      simpa using buildCalleeInstCtx_monoEnv hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty κ0
        [pairId] [r_pair] hresList_pair hshList_pair [] []
    have hκ_sw_len : κ_sw.tyArgs.length = 1 := by
      have hm := congrArg (fun m => m.tyArgs.length) hκ_sw_mono
      simpa [InstCtx.monoEnv] using hm
    obtain ⟨I, hκ_sw_tys⟩ := List.length_eq_one_iff.mp hκ_sw_len
    have hI_rty : I.resolvedTy = r_pair := by
      have hm := hκ_sw_mono
      unfold InstCtx.monoEnv at hm
      rw [hκ_sw_tys] at hm
      exact (show I.resolvedTy = r_pair ∧ κ_sw.constArgs = [] ∧ κ_sw.traitArgs = [] by simpa using hm).1
    obtain ⟨hvalid, hspec_wand, htrans⟩ := swap_inst_pair TermPost SwapG1 OptG1 tbl (fun _ => none)
      hpoly hadts hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
      κ0 r_pair hres_pair fnName_sw fn_sw hkey_sw hfn_sw
    have hκ_sw_norm : EnvDynKeysNorm κ_sw.monoEnv :=
      hκ_sw_mono ▸ monoEnv_singleton_dynKeysNorm κ0 harg_nil htr_nil pairId r_pair hres_pair
    have hstd_sw : StandardFunInst X86_64 pc.bundle pc.env.prog tbl swapPolyFun κ_sw.monoEnv fn_sw :=
      hinst_swap κ_sw fnName_sw fn_sw hκ_sw_norm (hκ_sw_mono ▸ hkey_sw) hfn_sw
    have hspec_sw : ⊢@{IProp GF}
        lfn_spec pc TermPost fn_sw ((swapPolySpec pc (SemCtx.empty (GF := GF)) SwapG1).spec κ_sw hvalid) := by
      iapply (swapPolySpec_verified TermPost SwapG1 κ_sw tbl fn_sw hvalid hstd_sw)
      ipureintro; exact ⟨hpoly, hwide⟩
    let R1 : IProp GF := iprop(
      stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 ∗
      live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
      alloc_info (T := X86_64) id7 .Stack ba7 sz_pair al_pair ∗
      alloc_info (T := X86_64) id6 .Stack ba6 sz_pair al_pair ∗
      (∀ (ret_val : MrValue) (caller_th' : Thread (BasicMem X86_64)),
        ⌜({ stack := callers ++ [caller_fr], state := ThreadState.Enabled, unwind_payloads := up } :
            Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        mainSpec.Post γt ret_val -∗
        NaPool γt F -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val r_unit.ty -∗
        threadWP pc.env TermPost tid caller_th'))
    iapply (main_call_swap_wp hpoly hwide hFuel hInit κ0 κ_sw γt γf TermPost tid callers caller_fr fr1_end up
      mainFn pairId 6 7 8 9 10 2 id6 id7 id8 id9 id10 ba6 ba7 ba8 ba9 ba10 ℓ6 ℓ7
      (.tuple [.int 10, .int 20]) (.tuple [.int 30, .int 40])
      (sz0 := sz0) (al0 := al0)
      I hvalid hκ_sw_tys hκ_sw_mono hI_rty hunit_ty hres_pair hpair_lay hpair_pt hpair_inh hpair_po hpair_nsp
      hpair_sz_inb hpos6 hal6 hend6 hpos7 hal7 hend7 hpair_ref_eq hwf_ref_pair
      rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
      rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
      (Or.inr (by simp [LLBCVal.hasNoOuterAdt])) (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))
      (fun h => by cases h) (fun h => by cases h) hmfn_8 hmfn_9 hmfn_10 hfr1_end_fn hget8_end hget9_end hget10_end
      mbb1' fnName_sw fn_sw fnPtr_sw hfr1_end_bb hlen' hterm1 rfl hfn_sw hfnptr_sw hstd_sw hspec_sw
      (fun γt' p v h1 h2 => (htrans γt' p v h1 h2).mpr) R1 ?_)
    · iintro ⟨⟨Htok0'', Hpts0_u'', Hcaller_u'', #Hinfo7'', #Hinfo6'', Hpost_ret''⟩,
        Htok10'', Hpts10'', Htok9'', Hpts9'', Htok8'', Hpts8'', Hfrag6''', Hfrag7''', Hmut6'', Hmut7''⟩
      have hgp_tv0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0) := by
        rw [getPolyTy?_eq_of_eq hpoly]; rfl
      have hres_pair_c : ∃ rc, κ_sw.resolvePoly? tv0Id false 64 = .ok rc ∧ rc.ty = r_pair.ty ∧
          rc.pointee.layout.isSized = true ∧ rc.pointee.freeze = r_pair.pointee.freeze := by
        unfold InstCtx.resolvePoly? MiniRust.Poly.resolvePoly?
        rw [hgp_tv0]
        simp only [bind, Except.bind, Pure.pure, Except.pure, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, InstCtx.monoEnv, hκ_sw_tys, List.map_cons, List.getElem?_cons_zero, hI_rty, hpair_po, Bool.false_and]
        exact ⟨_, rfl, rfl, (by rw [hpair_pt]; rfl), rfl⟩
      rw [show (callers ++ [caller_fr]) ++ [fr1_end.jumpToBlock ⟨mkName 2⟩] =
        callers ++ [caller_fr, fr1_end.jumpToBlock ⟨mkName 2⟩] by simp [List.append_assoc]]
      iapply (main_block2_wp hpoly hadts hwide hFuel hInit κ0 κ_sw γt γf TermPost tid callers caller_fr
        (fr1_end.jumpToBlock ⟨mkName 2⟩) up nb ub caller_ret_ptr ret_ptr mainFn hstd harg_nil hc_nil htr_nil
        hinst_swap hinst_opt hfn_ptrs
        (by dsimp [StackFrame.jumpToBlock]; exact hfr1_end_fn)
        (by dsimp [StackFrame.jumpToBlock]; exact hfr1_end_pop)
        rfl rfl locals0 hloc0_entries id0 sz0 al0 hret_prov hret_pos hret_al
        id6 id7 id8 id9 id10 ba6 ba7 ba8 ba9 ba10
        hres_unit hunit_ty hunit_lay hres_pair hpair_lay hres_pair_c hres_ref_pair href_pair_lay
        rfl
        ℓ6 ℓ7 (.tuple [.int 30, .int 40]) (.tuple [.int 10, .int 20])
        rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
        rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
        (Or.inr (by simp [LLBCVal.hasNoOuterAdt])) (Or.inr (by simp [LLBCVal.hasNoOuterAdt])))
      iframe Htok0'' Hpts0_u'' Hcaller_u'' Htok10'' Hpts10'' Htok9'' Hpts9'' Htok8'' Hpts8''
        Hfrag7''' Hinfo7'' Hmut7'' Hfrag6''' Hinfo6'' Hmut6'' Hpost_ret''
    isplitl [Htok0' Hpts0_u' Hcaller_u' Hpost_ret']
    · dsimp only [R1]; iframe Htok0' Hpts0_u' Hcaller_u' Hinfo7' Hinfo6' Hpost_ret'
    iframe Htok10' Hpts10_u' Htok9' Hpts9' Htok8' Hpts8'
      Hfrag6'' Haddr6' Hmut6' Hinb6' Hfrag7'' Haddr7' Hmut7' Hinb7'
  -- Step through the 14 statements of Block 1!
  rw [show callers ++ [caller_fr, fr1] = (callers ++ [caller_fr]) ++ [fr1] from by simp [List.append_assoc]]
  iapply (lcfg_polyStmtsWP_sound κ0 γt γf TermPost tid _ tbl mbb1' TermCont hret_term
    (.cons hst0 (.cons hst1 (.cons hst2 (.cons hst3 (.cons hst4 (.cons hst5 (.cons hst6
      (.cons hst7 (.cons hst8 (.cons hst9 (.cons hst10 (.cons hst11 (.cons hst12 (.cons hst13 .nil))))))))))))))
    [] (callers ++ [caller_fr]) fr1 up rfl hfr1_bb hfr1_stmt)
  -- 1.0..1.4: StorageDead 5, 4, 3, 2, 1
  iapply (main_polyStmtsWP_storageDead_live κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr1 up
    5 r_unit.ty ptr5 locs4 id5 (.Tuple []) hst0
    (by rw [hfr1_fn]; exact hmfn_5) hunit_lay hrem5 rfl) $$ Htok5 [Hpts5]
  · dsimp only [ptr5, stackPlace]; iexact Hpts5
  iapply (main_polyStmtsWP_storageDead_live κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr1_1 up
    4 r_ref_unit.ty ptr4 locs3 id4 (.Ptr (stackPlace id2 ba2).ptr) hst1
    (by simpa [fr1_1, hfr1_fn] using hmfn_4) href_unit_lay hrem4 rfl) $$ Htok4 [Hpts4]
  · dsimp only [ptr4, stackPlace]; iexact Hpts4
  iapply (main_polyStmtsWP_storageDead_live κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr1_2 up
    3 r_ref_unit.ty ptr3 locs2 id3 (.Ptr (stackPlace id1 ba1).ptr) hst2
    (by simpa [fr1_2, fr1_1, hfr1_fn] using hmfn_3) href_unit_lay hrem3 rfl) $$ Htok3 [Hpts3]
  · dsimp only [ptr3, stackPlace]; iexact Hpts3
  iapply (main_polyStmtsWP_storageDead_live κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr1_3 up
    2 r_unit.ty ptr2 locs1 id2 mv2 hst3
    (by simpa [fr1_3, fr1_2, fr1_1, hfr1_fn] using hmfn_2) hunit_lay hrem2 rfl) $$ Htok2 [Hpts2]
  · dsimp only [ptr2, stackPlace]; iexact Hpts2
  iapply (main_polyStmtsWP_storageDead_live κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr1_4 up
    1 r_unit.ty ptr1 locals0 id1 mv1 hst4
    (by simpa [fr1_4, fr1_3, fr1_2, fr1_1, hfr1_fn] using hmfn_1) hunit_lay hrem1 rfl) $$ Htok1 [Hpts1]
  · dsimp only [ptr1, stackPlace]; iexact Hpts1
  -- 1.5: StorageLive 6
  have hget6_none : fr1_5.locals.get ⟨mkName 6⟩ = none :=
    main_specMap_get_none_of_not_mem locals0 ⟨mkName 6⟩ (hnot0 6 (by decide))
  iapply (main_polyStmtsWP_storageLive κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr1_5 up
    6 pairId hst5 hres_pair hpair_lay hpair_wf
    (by simpa [fr1_5, fr1_4, fr1_3, fr1_2, fr1_1, hfr1_fn] using hmfn_6) hget6_none)
  iintro %id6 %ba6 ⟨%hpos6, %hal6, %hend6⟩ #Hloc6 Hfrag6
  -- 1.6: Assign 6 Pair(10, 20)
  let ptr6_n : ThinPointer (BasicProvenance Unit) := { addr := ba6, provenance := some (id6, ()) }
  let locs6_n := locals0.insertOnly ⟨mkName 6⟩ ptr6_n
  let fr1_6 : StackFrame (BasicMem X86_64) := { fr1_5 with locals := locs6_n, next_stmt := fr1_5.next_stmt + 1 }
  have hfacts_10_20 := main_val_pair_facts hpoly hadts κ0 γt hres_pair harg_nil hc_nil htr_nil
    (a := 10) (b := 20) (by decide) (by decide)
  have hval_10_20 : ∀ mSrc,
      ValueInst X86_64 pc.bundle pc.env.prog tbl κ0.monoEnv
        (.Tuple [.Constant (.Int 10 scU32Int) u32Id, .Constant (.Int 20 scU32Int) u32Id] pairId) mSrc →
      ⊢@{IProp GF} LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          { stack := (callers ++ [caller_fr]) ++ [fr1_6], state := .Enabled, unwind_payloads := up }
          mSrc (fun mv mty => iprop(⌜mv = .Tuple [.Int 10, .Int 20] ∧ mty = r_pair.ty⌝)) := by
    intro mSrc hmSrc
    rw [main_valueInst_pair_consts hpoly hres_pair hmSrc]
    exact main_lval_pair_consts κ0 γt γf TermPost tid _ 10 20 r_pair.ty
  iapply (main_polyStmtsWP_assign_loc_uninit hFuel SemCtxOwnValWf.empty hwide κ0 γt γf TermPost tid
    (callers ++ [caller_fr]) fr1_6 up 6 pairId id6 ba6 hst6 hres_pair hpair_wf
    (.tuple [.int 10, .int 20]) (.Tuple [.Int 10, .Int 20]) rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
    (by rw [hpair_pt]; rfl) (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))
    hfacts_10_20.2.1 hfacts_10_20.2.2 hval_10_20) $$ Hloc6 Hfrag6
  iintro Hfrag6'
  -- 1.7: StorageLive 7
  let fr1_7 : StackFrame (BasicMem X86_64) := { fr1_6 with next_stmt := fr1_6.next_stmt + 1 }
  have hnot7_6 : ∀ p ∈ locs6_n.entries, p.1 ≠ ⟨mkName 7⟩ :=
    main_specMap_not_mem_insertOnly locals0 ⟨mkName 6⟩ ⟨mkName 7⟩ ptr6_n (by simp [mkName]) (hnot0 7 (by decide))
  have hget7_none : fr1_7.locals.get ⟨mkName 7⟩ = none :=
    main_specMap_get_none_of_not_mem locs6_n ⟨mkName 7⟩ hnot7_6
  iapply (main_polyStmtsWP_storageLive κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr1_7 up
    7 pairId hst7 hres_pair hpair_lay hpair_wf
    (by simpa [fr1_7, fr1_6, fr1_5, fr1_4, fr1_3, fr1_2, fr1_1, hfr1_fn] using hmfn_7) hget7_none)
  iintro %id7 %ba7 ⟨%hpos7, %hal7, %hend7⟩ #Hloc7 Hfrag7
  -- 1.8: Assign 7 Pair(30, 40)
  let ptr7_n : ThinPointer (BasicProvenance Unit) := { addr := ba7, provenance := some (id7, ()) }
  let locs7_n := locs6_n.insertOnly ⟨mkName 7⟩ ptr7_n
  let fr1_8 : StackFrame (BasicMem X86_64) := { fr1_7 with locals := locs7_n, next_stmt := fr1_7.next_stmt + 1 }
  have hfacts_30_40 := main_val_pair_facts hpoly hadts κ0 γt hres_pair harg_nil hc_nil htr_nil
    (a := 30) (b := 40) (by decide) (by decide)
  have hval_30_40 : ∀ mSrc,
      ValueInst X86_64 pc.bundle pc.env.prog tbl κ0.monoEnv
        (.Tuple [.Constant (.Int 30 scU32Int) u32Id, .Constant (.Int 40 scU32Int) u32Id] pairId) mSrc →
      ⊢@{IProp GF} LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          { stack := (callers ++ [caller_fr]) ++ [fr1_8], state := .Enabled, unwind_payloads := up }
          mSrc (fun mv mty => iprop(⌜mv = .Tuple [.Int 30, .Int 40] ∧ mty = r_pair.ty⌝)) := by
    intro mSrc hmSrc
    rw [main_valueInst_pair_consts hpoly hres_pair hmSrc]
    exact main_lval_pair_consts κ0 γt γf TermPost tid _ 30 40 r_pair.ty
  iapply (main_polyStmtsWP_assign_loc_uninit hFuel SemCtxOwnValWf.empty hwide κ0 γt γf TermPost tid
    (callers ++ [caller_fr]) fr1_8 up 7 pairId id7 ba7 hst8 hres_pair hpair_wf
    (.tuple [.int 30, .int 40]) (.Tuple [.Int 30, .Int 40]) rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
    (by rw [hpair_pt]; rfl) (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))
    hfacts_30_40.2.1 hfacts_30_40.2.2 hval_30_40) $$ Hloc7 Hfrag7
  iintro Hfrag7'
  -- 1.9: StorageLive 8
  let fr1_9 : StackFrame (BasicMem X86_64) := { fr1_8 with next_stmt := fr1_8.next_stmt + 1 }
  have hnot8_7 : ∀ p ∈ locs7_n.entries, p.1 ≠ ⟨mkName 8⟩ :=
    main_specMap_not_mem_insertOnly locs6_n ⟨mkName 7⟩ ⟨mkName 8⟩ ptr7_n (by simp [mkName])
      (main_specMap_not_mem_insertOnly locals0 ⟨mkName 6⟩ ⟨mkName 8⟩ ptr6_n (by simp [mkName]) (hnot0 8 (by decide)))
  have hget8_none : fr1_9.locals.get ⟨mkName 8⟩ = none :=
    main_specMap_get_none_of_not_mem locs7_n ⟨mkName 8⟩ hnot8_7
  iapply (main_polyStmtsWP_storageLive_uninit κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr1_9 up
    8 r_ref_pair.ty hst9
    (by simpa [fr1_9, fr1_8, fr1_7, fr1_6, fr1_5, fr1_4, fr1_3, fr1_2, fr1_1, hfr1_fn] using hmfn_8)
    href_pair_lay hwf_ref_pair hget8_none)
  iintro %id8 %ba8 ⟨%hpos8, _hal8, _hend8⟩ Htok8 Hpts8_u
  -- 1.10: Assign 8 (&mut 6)
  let ptr8_n : ThinPointer (BasicProvenance Unit) := { addr := ba8, provenance := some (id8, ()) }
  let locs8_n := locs7_n.insertOnly ⟨mkName 8⟩ ptr8_n
  let fr1_10 : StackFrame (BasicMem X86_64) := { fr1_9 with locals := locs8_n, next_stmt := fr1_9.next_stmt + 1 }
  have hget8_some : fr1_10.locals.get ⟨mkName 8⟩ = some ptr8_n := by
    dsimp only [fr1_10, locs8_n]; exact main_specMap_get_insertOnly_eq _ _ _
  icases stackSlotTok_extract_info id8 .Stack ba8 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) $$
    Htok8 with ⟨Htok8, #Hinfo8⟩
  have hloc6_mk : alloc_info (T := X86_64) id6 .Stack ba6 sz_pair al_pair ⊢@{IProp GF}
      localPlace X86_64 fr1_10 6 id6 ba6 r_pair.ty sz_pair al_pair := by
    iintro #Hi; unfold localPlace; isplitr
    · ipureintro; refine ⟨by simpa [fr1_10, fr1_9, fr1_8, fr1_7, fr1_6, fr1_5, fr1_4, fr1_3, fr1_2, fr1_1, hfr1_fn] using hmfn_6, ?_⟩
      dsimp only [fr1_10, locs8_n, locs7_n, locs6_n]
      exact (main_specMap_get_insertOnly_ne locs7_n ⟨mkName 8⟩ ⟨mkName 6⟩ ptr8_n (by decide)).trans
        ((main_specMap_get_insertOnly_ne locs6_n ⟨mkName 7⟩ ⟨mkName 6⟩ ptr7_n (by decide)).trans
          (main_specMap_get_insertOnly_eq _ _ _))
    iexact Hi
  iunfold localPlace at Hloc6
  icases Hloc6 with ⟨_, #Hinfo6⟩
  ihave #Hloc6_10 := hloc6_mk $$ Hinfo6
  iapply (main_polyStmtsWP_assign_addrOf_mut hFuel SemCtxOwnValWf.empty hwide κ0 γt γf TermPost tid
    (callers ++ [caller_fr]) fr1_10 up 8 6 refMutPairId pairId id8 ba8 r_ref_pair
    id6 ba6 (.tuple [.int 10, .int 20]) hst10 hpair_ref_eq hres_ref_pair hres_pair hwf_ref_pair hpair_lay hpair_pt hpair_inh
    hpos6 hend6 hal6 hpair_sz_inb rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
    (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))
    (by simpa [fr1_10, fr1_9, fr1_8, fr1_7, fr1_6, fr1_5, fr1_4, fr1_3, fr1_2, fr1_1, hfr1_fn] using hmfn_8)
    hget8_some) $$ Hinfo8 Hpts8_u Hloc6_10 Hfrag6'
  iintro %ℓ6 #Haddr6 Hfrag6'' Hmut6 #Hinb6 Hpts8
  -- 1.11: StorageLive 9
  let fr1_11 : StackFrame (BasicMem X86_64) := { fr1_10 with next_stmt := fr1_10.next_stmt + 1 }
  have hnot9_8 : ∀ p ∈ locs8_n.entries, p.1 ≠ ⟨mkName 9⟩ :=
    main_specMap_not_mem_insertOnly locs7_n ⟨mkName 8⟩ ⟨mkName 9⟩ ptr8_n (by simp [mkName])
      (main_specMap_not_mem_insertOnly locs6_n ⟨mkName 7⟩ ⟨mkName 9⟩ ptr7_n (by simp [mkName])
        (main_specMap_not_mem_insertOnly locals0 ⟨mkName 6⟩ ⟨mkName 9⟩ ptr6_n (by simp [mkName]) (hnot0 9 (by decide))))
  have hget9_none : fr1_11.locals.get ⟨mkName 9⟩ = none :=
    main_specMap_get_none_of_not_mem locs8_n ⟨mkName 9⟩ hnot9_8
  iapply (main_polyStmtsWP_storageLive_uninit κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr1_11 up
    9 r_ref_pair.ty hst11
    (by simpa [fr1_11, fr1_10, fr1_9, fr1_8, fr1_7, fr1_6, fr1_5, fr1_4, fr1_3, fr1_2, fr1_1, hfr1_fn] using hmfn_9)
    href_pair_lay hwf_ref_pair hget9_none)
  iintro %id9 %ba9 ⟨%hpos9, _hal9, _hend9⟩ Htok9 Hpts9_u
  -- 1.12: Assign 9 (&mut 7)
  let ptr9_n : ThinPointer (BasicProvenance Unit) := { addr := ba9, provenance := some (id9, ()) }
  let locs9_n := locs8_n.insertOnly ⟨mkName 9⟩ ptr9_n
  let fr1_12 : StackFrame (BasicMem X86_64) := { fr1_11 with locals := locs9_n, next_stmt := fr1_11.next_stmt + 1 }
  have hget9_some : fr1_12.locals.get ⟨mkName 9⟩ = some ptr9_n := by
    dsimp only [fr1_12, locs9_n]; exact main_specMap_get_insertOnly_eq _ _ _
  icases stackSlotTok_extract_info id9 .Stack ba9 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) $$
    Htok9 with ⟨Htok9, #Hinfo9⟩
  have hloc7_mk : alloc_info (T := X86_64) id7 .Stack ba7 sz_pair al_pair ⊢@{IProp GF}
      localPlace X86_64 fr1_12 7 id7 ba7 r_pair.ty sz_pair al_pair := by
    iintro #Hi; unfold localPlace; isplitr
    · ipureintro; refine ⟨by simpa [fr1_12, fr1_11, fr1_10, fr1_9, fr1_8, fr1_7, fr1_6, fr1_5, fr1_4, fr1_3, fr1_2, fr1_1, hfr1_fn] using hmfn_7, ?_⟩
      dsimp only [fr1_12, locs9_n, locs8_n, locs7_n]
      exact (main_specMap_get_insertOnly_ne locs8_n ⟨mkName 9⟩ ⟨mkName 7⟩ ptr9_n (by decide)).trans
        ((main_specMap_get_insertOnly_ne locs7_n ⟨mkName 8⟩ ⟨mkName 7⟩ ptr8_n (by decide)).trans
          (main_specMap_get_insertOnly_eq _ _ _))
    iexact Hi
  iunfold localPlace at Hloc7
  icases Hloc7 with ⟨_, #Hinfo7⟩
  ihave #Hloc7_12 := hloc7_mk $$ Hinfo7
  iapply (main_polyStmtsWP_assign_addrOf_mut hFuel SemCtxOwnValWf.empty hwide κ0 γt γf TermPost tid
    (callers ++ [caller_fr]) fr1_12 up 9 7 refMutPairId pairId id9 ba9 r_ref_pair
    id7 ba7 (.tuple [.int 30, .int 40]) hst12 hpair_ref_eq hres_ref_pair hres_pair hwf_ref_pair hpair_lay hpair_pt hpair_inh
    hpos7 hend7 hal7 hpair_sz_inb rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
    (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))
    (by simpa [fr1_12, fr1_11, fr1_10, fr1_9, fr1_8, fr1_7, fr1_6, fr1_5, fr1_4, fr1_3, fr1_2, fr1_1, hfr1_fn] using hmfn_9)
    hget9_some) $$ Hinfo9 Hpts9_u Hloc7_12 Hfrag7'
  iintro %ℓ7 #Haddr7 Hfrag7'' Hmut7 #Hinb7 Hpts9
  -- 1.13: StorageLive 10
  let fr1_13 : StackFrame (BasicMem X86_64) := { fr1_12 with next_stmt := fr1_12.next_stmt + 1 }
  have hnot10_9 : ∀ p ∈ locs9_n.entries, p.1 ≠ ⟨mkName 10⟩ :=
    main_specMap_not_mem_insertOnly locs8_n ⟨mkName 9⟩ ⟨mkName 10⟩ ptr9_n (by simp [mkName])
      (main_specMap_not_mem_insertOnly locs7_n ⟨mkName 8⟩ ⟨mkName 10⟩ ptr8_n (by simp [mkName])
        (main_specMap_not_mem_insertOnly locs6_n ⟨mkName 7⟩ ⟨mkName 10⟩ ptr7_n (by simp [mkName])
          (main_specMap_not_mem_insertOnly locals0 ⟨mkName 6⟩ ⟨mkName 10⟩ ptr6_n (by simp [mkName]) (hnot0 10 (by decide)))))
  have hget10_none : fr1_13.locals.get ⟨mkName 10⟩ = none :=
    main_specMap_get_none_of_not_mem locs9_n ⟨mkName 10⟩ hnot10_9
  iapply (main_polyStmtsWP_storageLive_uninit κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr1_13 up
    10 r_unit.ty hst13
    (by simpa [fr1_13, fr1_12, fr1_11, fr1_10, fr1_9, fr1_8, fr1_7, fr1_6, fr1_5, fr1_4, fr1_3, fr1_2, fr1_1, hfr1_fn] using hmfn_10)
    hunit_lay hwf_unit hget10_none)
  iintro %id10 %ba10 ⟨%hpos10, _hal10, _hend10⟩ Htok10 Hpts10_u
  unfold PolyStmtsWP
  iexists id6, id7, id8, id9, id10, ba6, ba7, ba8, ba9, ba10, ℓ6, ℓ7
  isplitr
  · ipureintro; refine ⟨hpos6, hal6, hend6, hpos7, hal7, hend7, hpos8, hpos9, hpos10, ?_⟩
    dsimp only [th1_end_fn, fr1_end_fn, fr1_13, fr1_12, fr1_11, fr1_10, fr1_9, fr1_8, fr1_7, fr1_6, fr1_5,
      locs9_n, locs8_n, locs7_n, locs6_n, ptr6_n, ptr7_n, ptr8_n, ptr9_n]
    simp [List.append_assoc]
  iframe Htok0 Hpts0_u Hcaller_u Htok10 Hpts10_u Htok9 Hpts9 Htok8 Hpts8
    Hfrag6'' Hinfo6 Haddr6 Hmut6 Hinb6 Hfrag7'' Hinfo7 Haddr7 Hmut7 Hinb7 Hpost_ret

/-- Pure helper unpacking `mainPolyFun` block 0 (`StorageLive 1..5`, two `()` locals,
    two `&mut ()` refs, `Call swap<()>`). -/
private theorem main_bb0_stmts_inst
    {pc : ProgCtx X86_64} {tbl : MonoTables} {monoEnv : MonoEnv} {mainFn : Function}
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl mainPolyFun monoEnv mainFn)
    {r_unit : ResolvedTy}
    (hres_unit : MiniRust.Poly.resolvePoly? X86_64 pc.bundle monoEnv unitId false 64 = .ok r_unit) :
    ∃ (ms0 ms1 ms2 ms3 ms4 ms5 ms6 ms7 ms8 : MiniRust.Statement)
      (fnName_sw : FnName) (fn_sw : Function) (mKind0 : BbKind),
      let mTerm0 := Terminator.Call (.Constant (.FnPointer fnName_sw) (.Ptr .FnPtr)) .Rust
        [.ByValue (.Load (.Local ⟨mkName 3⟩)), .ByValue (.Load (.Local ⟨mkName 4⟩))]
        (.Local ⟨mkName 5⟩) (some ⟨mkName 1⟩) none
      mainFn.blocks.get ⟨mkName 0⟩ =
        some ⟨[ms0, ms1, ms2, ms3, ms4, ms5, ms6, ms7, ms8], mTerm0, mKind0⟩ ∧
      tbl.fnOfKey { funId := swapFunId, env := { tyArgs := [r_unit], constArgs := [], traitArgs := [] } } = some fnName_sw ∧
      pc.env.prog.functions.get fnName_sw = some fn_sw ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageLive 1) ms0 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.Assign (.Local 1) (.Tuple [] unitId)) ms1 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageLive 2) ms2 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.Assign (.Local 2) (.Tuple [] unitId)) ms3 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageLive 3) ms4 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.Assign (.Local 3) (.AddrOf (.Local 1) refMutUnitId)) ms5 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageLive 4) ms6 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.Assign (.Local 4) (.AddrOf (.Local 2) refMutUnitId)) ms7 ∧
      StmtInst X86_64 pc.bundle pc.env.prog tbl monoEnv (.StorageLive 5) ms8 ∧
      TermInst X86_64 pc.bundle pc.env.prog tbl monoEnv
        (.Call (.Fun { funId := swapFunId, typeArgs := [unitId], constArgs := [], traitRefs := [] })
          .Rust [.ByValue (.Load (.Local 3)), .ByValue (.Load (.Local 4))] (.Local 5) (some 1) none) mTerm0 := by
  let pbb0 : PolyBasicBlock := {
    statements := [
      .StorageLive 1, .Assign (.Local 1) (.Tuple [] unitId),
      .StorageLive 2, .Assign (.Local 2) (.Tuple [] unitId),
      .StorageLive 3, .Assign (.Local 3) (.AddrOf (.Local 1) refMutUnitId),
      .StorageLive 4, .Assign (.Local 4) (.AddrOf (.Local 2) refMutUnitId),
      .StorageLive 5
    ]
    terminator := .Call (.Fun { funId := swapFunId, typeArgs := [unitId], constArgs := [], traitRefs := [] })
      .Rust [.ByValue (.Load (.Local 3)), .ByValue (.Load (.Local 4))] (.Local 5) (some 1) none
    kind := .Regular
  }
  obtain ⟨mbb0, hmbb0_get, hbi0⟩ := hstd.blocks_ok 0 pbb0 (by simp [mainPolyFun, pbb0])
  rcases mbb0 with ⟨mStmts0, mTerm0, mKind0⟩
  rcases hbi0 with ⟨hstmts0, hterm0, _hkind0⟩
  have hstmts0' := StmtListInst.to_listRel_of_no_local_nonEntry_validate hstmts0 (by simp [pbb0])
  rcases hstmts0' with _ | ⟨hst0, hstmts0'⟩; rcases hstmts0' with _ | ⟨hst1, hstmts0'⟩
  rcases hstmts0' with _ | ⟨hst2, hstmts0'⟩; rcases hstmts0' with _ | ⟨hst3, hstmts0'⟩
  rcases hstmts0' with _ | ⟨hst4, hstmts0'⟩; rcases hstmts0' with _ | ⟨hst5, hstmts0'⟩
  rcases hstmts0' with _ | ⟨hst6, hstmts0'⟩; rcases hstmts0' with _ | ⟨hst7, hstmts0'⟩
  rcases hstmts0' with _ | ⟨hst8, hstmts0'⟩
  cases hstmts0'
  rename_i ms0 ms1 ms2 ms3 ms4 ms5 ms6 ms7 ms8
  have hterm0_cp := hterm0
  obtain ⟨fnName_sw, fn_sw, mArgs, mRet, hmTerm0, hkey_sw, hfn_sw, hargs, hret⟩ :=
    main_termInst_call_oneArgFun hres_unit (fun _ _ h => by cases h) hterm0
  subst hmTerm0
  rcases hargs with _ | ⟨ha0, hargs⟩
  rcases hargs with _ | ⟨ha1, hargs⟩
  cases hargs
  cases ha0 with | byValue _ _ hv0 => cases hv0 with | load _ _ hp0 => cases hp0 with | «local» =>
  cases ha1 with | byValue _ _ hv1 => cases hv1 with | load _ _ hp1 => cases hp1 with | «local» =>
  cases hret with | «local» =>
  exact ⟨ms0, ms1, ms2, ms3, ms4, ms5, ms6, ms7, ms8, fnName_sw, fn_sw, mKind0,
    hmbb0_get, hkey_sw, hfn_sw, hst0, hst1, hst2, hst3, hst4, hst5, hst6, hst7, hst8, hterm0_cp⟩

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Symbolic-fuel `.FnDef` resolution in 0.01s. -/
private theorem resolvePoly?_fnDef_succ (bundle : PolyBundle) (env : MonoEnv)
    {id : PolyTyId} (allowPo : Bool) (fuel' : Nat) (nst nnt : Bool := true)
    (hgp : getPolyTy? bundle id = .ok .FnDef) :
    MiniRust.Poly.resolvePoly? X86_64 bundle env id allowPo (fuel' + 1) nst nnt =
      .ok {
        ty := MiniRust.unitTy,
        pointee := {
          layout := .Sized Size.ZERO Align.ONE,
          inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true
        }
      } := by
  unfold MiniRust.Poly.resolvePoly?; rw [hgp]; rfl

/-- Verified Block 0 of `mainPolyFun`: allocate & initialize two ZST `()` locals `1, 2`,
    borrow `&mut ()` refs `3, 4`, call `swap<()>` via `swap_inst_zst`, and jump to Block 1
    (`main_block1_wp`). -/
private theorem main_block0_wp
    {pc : ProgCtx X86_64} {tbl : MonoTables}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (hwide : Target.WidePtrWf X86_64)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hInit : pc.env.prog.InitOk X86_64 = true)
    (κ0 : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF)))
    (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (callers : SpecList (StackFrame (BasicMem X86_64)))
    (caller_fr fr0 : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
    (mainFn : Function)
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl mainPolyFun κ0.monoEnv mainFn)
    (harg_nil : κ0.tyArgs = []) (hc_nil : κ0.constArgs = []) (htr_nil : κ0.traitArgs = [])
    (hinst_swap : ∀ (κ : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF))) (fnName : FnName) (func : Function),
      EnvDynKeysNorm κ.monoEnv →
      tbl.fnOfKey { funId := swapFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl swapPolyFun κ.monoEnv func)
    (hinst_opt : ∀ (κ : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF))) (fnName : FnName) (func : Function),
      EnvDynKeysNorm κ.monoEnv →
      tbl.fnOfKey { funId := matchOptFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl matchOptPolyFun κ.monoEnv func)
    (hfn_ptrs : ∀ {fnName func}, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hfr0_fn : fr0.func = mainFn)
    (hfr0_pop : fr0.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hfr0_blk : fr0.next_block = ⟨mkName 0⟩)
    (hfr0_stmt : fr0.next_stmt = 0)
    (locals0 : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hloc0_entries : locals0.entries = [(⟨mkName 0⟩, ret_ptr)])
    (hfr0_locs : fr0.locals = locals0)
    (id0 : AllocId) (sz0 : Size) (al0 : Align)
    (hret_prov : ret_ptr.provenance = some (id0, ()))
    (hret_pos : 0 < ret_ptr.addr) (hret_al : al0.isAligned ret_ptr.addr = true)
    {r_unit : ResolvedTy}
    (hres_unit : κ0.resolvePoly? unitId false 64 = .ok r_unit)
    (hunit_ty : r_unit.ty = MiniRust.unitTy)
    (hunit_lay : r_unit.ty.layout? X86_64 = some (.Sized sz0 al0)) :
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 ∗
    live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
    live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
    (∀ (ret_val : MrValue) (caller_th' : Thread (BasicMem X86_64)),
      ⌜({ stack := callers ++ [caller_fr], state := ThreadState.Enabled, unwind_payloads := up } :
          Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
      mainSpec.Post γt ret_val -∗
      NaPool γt F -∗
      live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val r_unit.ty -∗
      threadWP pc.env TermPost tid caller_th') ⊢@{IProp GF}
      LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr, fr0], state := .Enabled, unwind_payloads := up } := by
  obtain ⟨r_unit_d, hres_unit_d, hunit_d_ty, hunit_d_pt⟩ := swap_resolvePoly?_unitId hpoly κ0
  have hr_unit_eq : r_unit = r_unit_d := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit_d := hres_unit_d
    rw [h1] at h0; exact (Except.ok.inj h0).symm
  have hunit_pt : r_unit.pointee.layout = .Sized sz0 al0 := by
    have hl := κ0.resolvePoly?_layout hres_unit
    exact Option.some.inj (hl.symm.trans hunit_lay)
  have hgp_unit : getPolyTy? pc.bundle unitId = .ok .FnDef := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hunit_inh : r_unit.pointee.inhabited = true := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
    rw [resolvePoly?_fnDef_succ pc.bundle κ0.monoEnv false 63 true true hgp_unit] at h0
    rw [← Except.ok.inj h0]
  have hunit_po : r_unit.isPointeeOnly = false :=
    resolvePoly?_not_pointeeOnly 64 κ0.monoEnv unitId r_unit hres_unit
  have hunit_nsp : r_unit.ty.hasNoSafePtrs = true := by
    rw [hunit_ty]; simp [MiniRust.unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hsz0_eq : sz0 = Size.ZERO := by
    have h0 : LayoutStrategy.Sized sz0 al0 = .Sized Size.ZERO Align.ONE := hunit_pt.symm.trans (hr_unit_eq ▸ hunit_d_pt)
    cases h0; rfl
  have hunit_sz_inb : SpecInt.inBounds sz0.bytes .Signed (Target.ptrSize X86_64) = true := by
    rw [hsz0_eq]; decide
  have hwf_unit : r_unit.ty.Wf X86_64 pc.env.prog := κ0.resolvePoly?_ty_wf hres_unit
  have hgp_ref_unit : getPolyTy? pc.bundle refMutUnitId = .ok (.Ref .Mutable unitId) := by
    rw [getPolyTy?_eq_of_eq hpoly]; rfl
  have hres_unit_63 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 63 false false = .ok r_unit := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 true true = .ok r_unit := hres_unit
    rw [resolvePoly?_fnDef_succ pc.bundle κ0.monoEnv false 62 false false hgp_unit]
    rw [resolvePoly?_fnDef_succ pc.bundle κ0.monoEnv false 63 true true hgp_unit] at h0
    exact h0
  obtain ⟨r_ref_unit, hres_ref_unit, hunit_ref_eq, _hunit_ref_pt⟩ :=
    main_resolve_refMut κ0 hgp_ref_unit hres_unit_63 hunit_pt
  have href_unit_lay : r_ref_unit.ty.layout? X86_64 =
      some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)) := by
    have hmk : r_unit.pointee.layout.metaKind = .None := by rw [hunit_pt]; rfl
    rw [hunit_ref_eq]
    simp [Ty.layout?, PtrType.metaKind, hmk]
  have hwf_ref_unit : r_ref_unit.ty.Wf X86_64 pc.env.prog := κ0.resolvePoly?_ty_wf hres_ref_unit
  obtain ⟨ms0, ms1, ms2, ms3, ms4, ms5, ms6, ms7, ms8, fnName_sw, fn_sw, mKind0,
      hmbb0_get, hkey_sw, hfn_sw, hst0, hst1, hst2, hst3, hst4, hst5, hst6, hst7, hst8, hterm0⟩ :=
    main_bb0_stmts_inst hstd hres_unit
  let mbb0' : BasicBlock :=
    ⟨[ms0, ms1, ms2, ms3, ms4, ms5, ms6, ms7, ms8],
      .Call (.Constant (.FnPointer fnName_sw) (.Ptr .FnPtr)) .Rust
        [.ByValue (.Load (.Local ⟨mkName 3⟩)), .ByValue (.Load (.Local ⟨mkName 4⟩))]
        (.Local ⟨mkName 5⟩) (some ⟨mkName 1⟩) none, mKind0⟩
  have hfr0_bb : fr0.func.blocks.get fr0.next_block = some mbb0' := by
    rw [hfr0_fn, hfr0_blk]; exact hmbb0_get
  obtain ⟨fnPtr_sw, hfnptr_sw⟩ := hfn_ptrs hfn_sw
  obtain ⟨r_1, hres_1, hmfn_1⟩ := hstd.locals_ok 1 unitId (by simp [mainPolyFun])
  have hr1_eq : r_1 = r_unit := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_1 := hres_1
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
    rw [h1] at h0; exact (Except.ok.inj h0).symm
  rw [hr1_eq] at hmfn_1
  obtain ⟨r_2, hres_2, hmfn_2⟩ := hstd.locals_ok 2 unitId (by simp [mainPolyFun])
  have hr2_eq : r_2 = r_unit := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_2 := hres_2
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
    rw [h1] at h0; exact (Except.ok.inj h0).symm
  rw [hr2_eq] at hmfn_2
  obtain ⟨r_3, hres_3, hmfn_3⟩ := hstd.locals_ok 3 refMutUnitId (by simp [mainPolyFun])
  have hr3_eq : r_3 = r_ref_unit := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutUnitId false 64 = .ok r_3 := hres_3
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutUnitId false 64 = _ := hres_ref_unit
    rw [h1] at h0; exact (Except.ok.inj h0).symm
  rw [hr3_eq] at hmfn_3
  obtain ⟨r_4, hres_4, hmfn_4⟩ := hstd.locals_ok 4 refMutUnitId (by simp [mainPolyFun])
  have hr4_eq : r_4 = r_ref_unit := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutUnitId false 64 = .ok r_4 := hres_4
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv refMutUnitId false 64 = _ := hres_ref_unit
    rw [h1] at h0; exact (Except.ok.inj h0).symm
  rw [hr4_eq] at hmfn_4
  obtain ⟨r_5, hres_5, hmfn_5⟩ := hstd.locals_ok 5 unitId (by simp [mainPolyFun])
  have hr5_eq : r_5 = r_unit := by
    have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_5 := hres_5
    have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
    rw [h1] at h0; exact (Except.ok.inj h0).symm
  rw [hr5_eq] at hmfn_5
  have hnot0 : ∀ (k : Nat), (⟨mkName k⟩ : LocalName) ≠ ⟨mkName 0⟩ → ∀ p ∈ locals0.entries, p.1 ≠ ⟨mkName k⟩ :=
    fun k hne p hp => by rw [hloc0_entries, List.mem_singleton] at hp; subst hp; exact hne.symm
  let fr0_end_fn : AllocId → AllocId → AllocId → AllocId → AllocId →
      Address → Address → Address → Address → Address → StackFrame (BasicMem X86_64) :=
    fun id1 id2 id3 id4 id5 ba1 ba2 ba3 ba4 ba5 =>
      { fr0 with
        locals := ((((locals0.insertOnly ⟨mkName 1⟩ { addr := ba1, provenance := some (id1, ()) }).insertOnly
          ⟨mkName 2⟩ { addr := ba2, provenance := some (id2, ()) }).insertOnly
          ⟨mkName 3⟩ { addr := ba3, provenance := some (id3, ()) }).insertOnly
          ⟨mkName 4⟩ { addr := ba4, provenance := some (id4, ()) }).insertOnly
          ⟨mkName 5⟩ { addr := ba5, provenance := some (id5, ()) },
        next_stmt := fr0.next_stmt + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 }
  let th0_end_fn : AllocId → AllocId → AllocId → AllocId → AllocId →
      Address → Address → Address → Address → Address → Thread (BasicMem X86_64) :=
    fun id1 id2 id3 id4 id5 ba1 ba2 ba3 ba4 ba5 =>
      { stack := callers ++ [caller_fr, fr0_end_fn id1 id2 id3 id4 id5 ba1 ba2 ba3 ba4 ba5],
        state := .Enabled, unwind_payloads := up }
  let TermCont : Thread (BasicMem X86_64) → IProp GF := fun th =>
    iprop(∃ (id1 id2 id3 id4 id5 : AllocId) (ba1 ba2 ba3 ba4 ba5 : Address) (ℓ1 ℓ2 : Loan),
      ⌜0 < ba1 ∧ al0.isAligned ba1 = true ∧
        SpecInt.inBounds (ba1 + sz0.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
        0 < ba2 ∧ al0.isAligned ba2 = true ∧
        SpecInt.inBounds (ba2 + sz0.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
        0 < ba3 ∧ 0 < ba4 ∧ 0 < ba5 ∧
        th = th0_end_fn id1 id2 id3 id4 id5 ba1 ba2 ba3 ba4 ba5⌝ ∗
      stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 ∗
      live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
      stackSlotTok X86_64 id5 .Stack ba5 sz0 al0 ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id5 ba5) (.own 1) r_unit.ty ∗
      stackSlotTok X86_64 id4 .Stack ba4 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
      live_place_pts X86_64 pc.env (stackPlace id4 ba4) (.own 1) (.Ptr (stackPlace id2 ba2).ptr) r_ref_unit.ty ∗
      stackSlotTok X86_64 id3 .Stack ba3 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
      live_place_pts X86_64 pc.env (stackPlace id3 ba3) (.own 1) (.Ptr (stackPlace id1 ba1).ptr) r_ref_unit.ty ∗
      locOwn (GF := GF) γf (.alloc id1) unitId (.loanMut ℓ1) ∗
      alloc_info (T := X86_64) id1 .Stack ba1 sz0 al0 ∗
      (ℓ1 ↦addr stackPlace id1 ba1) ∗
      (ℓ1 ↦mut[κ0, γt, unitId] .fnDef) ∗
      live_place_inbounds X86_64 (stackPlace id1 ba1) sz0 ∗
      locOwn (GF := GF) γf (.alloc id2) unitId (.loanMut ℓ2) ∗
      alloc_info (T := X86_64) id2 .Stack ba2 sz0 al0 ∗
      (ℓ2 ↦addr stackPlace id2 ba2) ∗
      (ℓ2 ↦mut[κ0, γt, unitId] .fnDef) ∗
      live_place_inbounds X86_64 (stackPlace id2 ba2) sz0 ∗
      (∀ (ret_val : MrValue) (caller_th' : Thread (BasicMem X86_64)),
        ⌜({ stack := callers ++ [caller_fr], state := ThreadState.Enabled, unwind_payloads := up } :
            Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        mainSpec.Post γt ret_val -∗
        NaPool γt F -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val r_unit.ty -∗
        threadWP pc.env TermPost tid caller_th'))
  have hret_term : ∀ callers' fr' up',
      fr'.func.blocks.get fr'.next_block = some mbb0' →
      (fr'.next_stmt == mbb0'.statements.len) = true →
      TermCont { stack := callers' ++ [fr'], state := .Enabled, unwind_payloads := up' } ⊢@{IProp GF}
        LCfgWP κ0 γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := callers' ++ [fr'], state := .Enabled, unwind_payloads := up' } := by
    intro callers' fr' up' hbb' hlen'
    iintro ⟨%id1, %id2, %id3, %id4, %id5, %ba1, %ba2, %ba3, %ba4, %ba5, %ℓ1, %ℓ2,
      ⟨%hpos1, %hal1, %hend1, %hpos2, %hal2, %hend2, %hpos3, %hpos4, %hpos5, %hth_eq⟩,
      Htok0', Hpts0_u', Hcaller_u', Htok5', Hpts5_u', Htok4', Hpts4', Htok3', Hpts3',
      Hfrag1'', #Hinfo1', #Haddr1', Hmut1', #Hinb1', Hfrag2'', #Hinfo2', #Haddr2', Hmut2', #Hinb2', Hpost_ret'⟩
    have hstk_eq := congrArg Thread.stack hth_eq
    have hup_eq := congrArg Thread.unwind_payloads hth_eq
    dsimp only at hstk_eq hup_eq
    let fr0_end : StackFrame (BasicMem X86_64) := fr0_end_fn id1 id2 id3 id4 id5 ba1 ba2 ba3 ba4 ba5
    have hcons : callers' = callers ++ [caller_fr] ∧ fr' = fr0_end := by
      have hrev := congrArg List.reverse hstk_eq
      dsimp only [th0_end_fn] at hrev
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at hrev
      injection hrev with h1 h2
      exact ⟨by simpa [List.reverse_append] using congrArg List.reverse h2, h1⟩
    rcases hcons with ⟨rfl, rfl⟩
    rw [hup_eq]
    rw [show callers ++ [caller_fr] ++ [fr0_end] = (callers ++ [caller_fr]) ++ [fr0_end] from rfl]
    have hfr0_end_fn : fr0_end.func = mainFn := by dsimp [fr0_end, fr0_end_fn]; exact hfr0_fn
    have hfr0_end_pop : fr0_end.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr := by
      dsimp [fr0_end, fr0_end_fn]; exact hfr0_pop
    have hfr0_end_bb : fr0_end.func.blocks.get fr0_end.next_block = some mbb0' := by
      simpa [fr0_end, fr0_end_fn, mbb0'] using hfr0_bb
    let ptr1_e : ThinPointer (BasicProvenance Unit) := { addr := ba1, provenance := some (id1, ()) }
    let ptr2_e : ThinPointer (BasicProvenance Unit) := { addr := ba2, provenance := some (id2, ()) }
    let ptr3_e : ThinPointer (BasicProvenance Unit) := { addr := ba3, provenance := some (id3, ()) }
    let ptr4_e : ThinPointer (BasicProvenance Unit) := { addr := ba4, provenance := some (id4, ()) }
    let ptr5_e : ThinPointer (BasicProvenance Unit) := { addr := ba5, provenance := some (id5, ()) }
    let locs1_e := locals0.insertOnly ⟨mkName 1⟩ ptr1_e
    let locs2_e := locs1_e.insertOnly ⟨mkName 2⟩ ptr2_e
    let locs3_e := locs2_e.insertOnly ⟨mkName 3⟩ ptr3_e
    let locs4_e := locs3_e.insertOnly ⟨mkName 4⟩ ptr4_e
    have hfr0_end_locs : fr0_end.locals = locs4_e.insertOnly ⟨mkName 5⟩ ptr5_e := rfl
    have hget3_end : fr0_end.locals.get ⟨mkName 3⟩ = some ptr3_e := by
      rw [hfr0_end_locs]
      exact (main_specMap_get_insertOnly_ne locs4_e ⟨mkName 5⟩ ⟨mkName 3⟩ ptr5_e (by decide)).trans
        ((main_specMap_get_insertOnly_ne locs3_e ⟨mkName 4⟩ ⟨mkName 3⟩ ptr4_e (by decide)).trans
          (main_specMap_get_insertOnly_eq locs2_e ⟨mkName 3⟩ ptr3_e))
    have hget4_end : fr0_end.locals.get ⟨mkName 4⟩ = some ptr4_e := by
      rw [hfr0_end_locs]
      exact (main_specMap_get_insertOnly_ne locs4_e ⟨mkName 5⟩ ⟨mkName 4⟩ ptr5_e (by decide)).trans
        (main_specMap_get_insertOnly_eq locs3_e ⟨mkName 4⟩ ptr4_e)
    have hget5_end : fr0_end.locals.get ⟨mkName 5⟩ = some ptr5_e := by
      rw [hfr0_end_locs]
      exact main_specMap_get_insertOnly_eq locs4_e ⟨mkName 5⟩ ptr5_e
    let SwapG0 : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF)) → LLBCThreadId → Loan → Loan → LLBCVal → LLBCVal → IProp GF :=
      fun _ _ ℓx ℓy vx vy => iprop(⌜ℓx = ℓ1 ∧ ℓy = ℓ2 ∧ vx = .fnDef ∧ vy = .fnDef⌝)
    let OptG0 : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF)) → LLBCThreadId → Loan → LLBCVal → IProp GF :=
      fun _ _ _ _ => iprop(True)
    let r_unit_c := (swap_resolvePoly?_unitId hpoly κ0).choose
    have hres_unit_c_spec : κ0.resolvePoly? unitId false 64 = .ok r_unit_c :=
      (swap_resolvePoly?_unitId hpoly κ0).choose_spec.1
    have hrunit_c_eq : r_unit_c = r_unit := by
      have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit_c := hres_unit_c_spec
      have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
      rw [h1] at h0; exact (Except.ok.inj h0).symm
    have hsh_unit : ShareablePoly κ0 unitId := unitId_shareable hpoly κ0
    have hresList_unit : [unitId].mapM (fun pty => κ0.resolvePoly? pty false 64) = .ok [r_unit_c] := by
      simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, Pure.pure, Except.pure]
      have hr : κ0.resolvePoly? unitId false 64 = .ok r_unit_c := hres_unit_c_spec
      rw [hr]
    have hshList_unit : ∀ pty ∈ [unitId], ShareablePoly κ0 pty := fun pty hp => by
      simp only [List.mem_singleton] at hp; subst hp; exact hsh_unit
    let κ_sw := buildCalleeInstCtx hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty κ0
      [unitId] [r_unit_c] hresList_unit hshList_unit [] []
    have hκ_sw_mono : κ_sw.monoEnv = { tyArgs := [r_unit], constArgs := [], traitArgs := [] } := by
      have hm : κ_sw.monoEnv = { tyArgs := [r_unit_c], constArgs := [], traitArgs := [] } := by
        simpa using buildCalleeInstCtx_monoEnv hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty κ0
          [unitId] [r_unit_c] hresList_unit hshList_unit [] []
      rw [hrunit_c_eq] at hm; exact hm
    have hκ_sw_len : κ_sw.tyArgs.length = 1 := by
      have hm := congrArg (fun m => m.tyArgs.length) hκ_sw_mono
      simpa [InstCtx.monoEnv] using hm
    obtain ⟨I, hκ_sw_tys⟩ := List.length_eq_one_iff.mp hκ_sw_len
    have hI_rty : I.resolvedTy = r_unit := by
      have hm := hκ_sw_mono
      unfold InstCtx.monoEnv at hm
      rw [hκ_sw_tys] at hm
      exact (show I.resolvedTy = r_unit ∧ κ_sw.constArgs = [] ∧ κ_sw.traitArgs = [] by simpa using hm).1
    obtain ⟨hvalid, hspec_wand, htrans⟩ := swap_inst_zst TermPost SwapG0 OptG0 tbl (fun _ => none)
      hpoly hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty κ0 fnName_sw fn_sw
      (fun r' hr' => by
        have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r' := hr'
        have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
        rw [h1] at h0; rw [← Except.ok.inj h0]; exact hkey_sw)
      hfn_sw
    have hκ_sw_norm : EnvDynKeysNorm κ_sw.monoEnv :=
      hκ_sw_mono ▸ monoEnv_singleton_dynKeysNorm κ0 harg_nil htr_nil unitId r_unit hres_unit
    have hstd_sw : StandardFunInst X86_64 pc.bundle pc.env.prog tbl swapPolyFun κ_sw.monoEnv fn_sw :=
      hinst_swap κ_sw fnName_sw fn_sw hκ_sw_norm (hκ_sw_mono ▸ hkey_sw) hfn_sw
    have hspec_sw : ⊢@{IProp GF}
        lfn_spec pc TermPost fn_sw ((swapPolySpec pc (SemCtx.empty (GF := GF)) SwapG0).spec κ_sw hvalid) := by
      iapply (swapPolySpec_verified TermPost SwapG0 κ_sw tbl fn_sw hvalid hstd_sw)
      ipureintro; exact ⟨hpoly, hwide⟩
    let R0 : IProp GF := iprop(
      stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 ∗
      live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
      live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) r_unit.ty ∗
      alloc_info (T := X86_64) id2 .Stack ba2 sz0 al0 ∗
      alloc_info (T := X86_64) id1 .Stack ba1 sz0 al0 ∗
      (∀ (ret_val : MrValue) (caller_th' : Thread (BasicMem X86_64)),
        ⌜({ stack := callers ++ [caller_fr], state := ThreadState.Enabled, unwind_payloads := up } :
            Thread (BasicMem X86_64)).jumpToBlock nb = .ret caller_th'⌝ -∗
        mainSpec.Post γt ret_val -∗
        NaPool γt F -∗
        live_place_pts X86_64 pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val r_unit.ty -∗
        threadWP pc.env TermPost tid caller_th'))
    iapply (main_call_swap_wp hpoly hwide hFuel hInit κ0 κ_sw γt γf TermPost tid callers caller_fr fr0_end up
      mainFn unitId 1 2 3 4 5 1 id1 id2 id3 id4 id5 ba1 ba2 ba3 ba4 ba5 ℓ1 ℓ2 .fnDef .fnDef
      (sz0 := sz0) (al0 := al0)
      I hvalid hκ_sw_tys hκ_sw_mono hI_rty hunit_ty hres_unit hunit_lay hunit_pt hunit_inh hunit_po hunit_nsp
      hunit_sz_inb hpos1 hal1 hend1 hpos2 hal2 hend2 hunit_ref_eq hwf_ref_unit
      rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
      rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
      (Or.inr (by simp [LLBCVal.hasNoOuterAdt])) (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))
      (fun h => by cases h) (fun h => by cases h) hmfn_3 hmfn_4 hmfn_5 hfr0_end_fn hget3_end hget4_end hget5_end
      mbb0' fnName_sw fn_sw fnPtr_sw hfr0_end_bb hlen' hterm0 rfl hfn_sw hfnptr_sw hstd_sw hspec_sw
      (fun γt' p v h1 h2 => (htrans γt' p v h1 h2).mpr) R0 ?_)
    · iintro ⟨⟨Htok0'', Hpts0_u'', Hcaller_u'', #Hinfo2'', #Hinfo1'', Hpost_ret''⟩,
        Htok5'', Hpts5'', Htok4'', Hpts4'', Htok3'', Hpts3'', Hfrag1''', Hfrag2''', Hmut1'', Hmut2''⟩
      have hgp_tv0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0) := by
        rw [getPolyTy?_eq_of_eq hpoly]; rfl
      have hres_unit_c_tv0 : ∃ rc, κ_sw.resolvePoly? tv0Id false 64 = .ok rc ∧ rc.ty = r_unit.ty ∧
          rc.pointee.layout.isSized = true ∧ rc.pointee.freeze = r_unit.pointee.freeze := by
        unfold InstCtx.resolvePoly? MiniRust.Poly.resolvePoly?
        rw [hgp_tv0]
        simp only [bind, Except.bind, Pure.pure, Except.pure, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, InstCtx.monoEnv, hκ_sw_tys, List.map_cons, List.getElem?_cons_zero, hI_rty, hunit_po, Bool.false_and]
        exact ⟨_, rfl, rfl, (by rw [hunit_pt]; rfl), rfl⟩
      rw [show (callers ++ [caller_fr]) ++ [fr0_end.jumpToBlock ⟨mkName 1⟩] =
        callers ++ [caller_fr, fr0_end.jumpToBlock ⟨mkName 1⟩] by simp [List.append_assoc]]
      iapply (main_block1_wp hpoly hadts hwide hFuel hInit κ0 κ_sw γt γf TermPost tid callers caller_fr
        (fr0_end.jumpToBlock ⟨mkName 1⟩) up nb ub caller_ret_ptr ret_ptr mainFn hstd harg_nil hc_nil htr_nil
        hinst_swap hinst_opt hfn_ptrs
        (by dsimp [StackFrame.jumpToBlock]; exact hfr0_end_fn)
        (by dsimp [StackFrame.jumpToBlock]; exact hfr0_end_pop)
        rfl rfl locals0 hloc0_entries id0 sz0 al0 hret_prov hret_pos hret_al
        id1 id2 id3 id4 id5 ba1 ba2 ba3 ba4 ba5
        hres_unit hunit_ty hunit_lay hres_unit_c_tv0 hres_ref_unit href_unit_lay
        rfl ℓ1 ℓ2 .fnDef .fnDef
        rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
        rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
        (Or.inr (by simp [LLBCVal.hasNoOuterAdt])) (Or.inr (by simp [LLBCVal.hasNoOuterAdt])))
      iframe Htok0'' Hpts0_u'' Hcaller_u'' Htok5'' Hpts5'' Htok4'' Hpts4'' Htok3'' Hpts3''
        Hfrag2''' Hinfo2'' Hmut2'' Hfrag1''' Hinfo1'' Hmut1'' Hpost_ret''
    isplitl [Htok0' Hpts0_u' Hcaller_u' Hpost_ret']
    · dsimp only [R0]; iframe Htok0' Hpts0_u' Hcaller_u' Hinfo2' Hinfo1' Hpost_ret'
    iframe Htok5' Hpts5_u' Htok4' Hpts4' Htok3' Hpts3' Hfrag1'' Haddr1' Hmut1' Hinb1' Hfrag2'' Haddr2' Hmut2' Hinb2'
  -- Step through the 9 statements of Block 0!
  iintro ⟨Htok0, Hpts0_u, Hcaller_u, Hpost_ret⟩
  rw [show callers ++ [caller_fr, fr0] = (callers ++ [caller_fr]) ++ [fr0] from by simp [List.append_assoc]]
  iapply (lcfg_polyStmtsWP_sound κ0 γt γf TermPost tid _ tbl mbb0' TermCont hret_term
    (.cons hst0 (.cons hst1 (.cons hst2 (.cons hst3 (.cons hst4 (.cons hst5
      (.cons hst6 (.cons hst7 (.cons hst8 .nil)))))))))
    [] (callers ++ [caller_fr]) fr0 up rfl hfr0_bb hfr0_stmt)
  -- 0.0: StorageLive 1
  have hget1_none : fr0.locals.get ⟨mkName 1⟩ = none := by
    rw [hfr0_locs]; exact main_specMap_get_none_of_not_mem locals0 ⟨mkName 1⟩ (hnot0 1 (by decide))
  iapply (main_polyStmtsWP_storageLive κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr0 up
    1 unitId hst0 hres_unit hunit_lay hwf_unit (by rw [hfr0_fn]; exact hmfn_1) hget1_none)
  iintro %id1 %ba1 ⟨%hpos1, %hal1, %hend1⟩ #Hloc1 Hfrag1
  -- 0.1: Assign 1 ()
  let ptr1_n : ThinPointer (BasicProvenance Unit) := { addr := ba1, provenance := some (id1, ()) }
  let locs1_n := locals0.insertOnly ⟨mkName 1⟩ ptr1_n
  let fr0_1 : StackFrame (BasicMem X86_64) :=
    { fr0 with locals := fr0.locals.insertOnly ⟨mkName 1⟩ ptr1_n, next_stmt := fr0.next_stmt + 1 }
  have hfacts_unit := main_val_unit_facts hpoly κ0 γt harg_nil hc_nil htr_nil
  have hval_unit1 : ∀ mSrc,
      ValueInst X86_64 pc.bundle pc.env.prog tbl κ0.monoEnv (.Tuple [] unitId) mSrc →
      ⊢@{IProp GF} LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          { stack := (callers ++ [caller_fr]) ++ [fr0_1], state := .Enabled, unwind_payloads := up }
          mSrc (fun mv mty => iprop(⌜mv = .Tuple [] ∧ mty = r_unit.ty⌝)) := by
    intro mSrc hmSrc
    cases hmSrc with | tuple _ _ _ mTy hrt hvl =>
    cases hvl with | nil =>
    have hres_ty : MiniRust.Poly.resolvePolyTy? X86_64 pc.bundle κ0.monoEnv unitId = .ok r_unit.ty := by
      unfold MiniRust.Poly.resolvePolyTy?
      have hr : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
      simp only [hr, Functor.map, Except.map]
    rw [hres_ty] at hrt; cases hrt
    exact main_lval_unit_tuple κ0 γt γf TermPost tid _ r_unit.ty
  iapply (main_polyStmtsWP_assign_loc_uninit hFuel SemCtxOwnValWf.empty hwide κ0 γt γf TermPost tid
    (callers ++ [caller_fr]) fr0_1 up 1 unitId id1 ba1 hst1 hres_unit hwf_unit
    .fnDef (.Tuple []) rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
    (by rw [hunit_pt]; rfl) (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))
    hfacts_unit.2.1 hfacts_unit.2.2 hval_unit1) $$ Hloc1 Hfrag1
  iintro Hfrag1'
  -- 0.2: StorageLive 2
  let fr0_2 : StackFrame (BasicMem X86_64) := { fr0_1 with next_stmt := fr0_1.next_stmt + 1 }
  have hnot2_1 : ∀ p ∈ locs1_n.entries, p.1 ≠ ⟨mkName 2⟩ :=
    main_specMap_not_mem_insertOnly locals0 ⟨mkName 1⟩ ⟨mkName 2⟩ ptr1_n (by simp [mkName]) (hnot0 2 (by decide))
  have hget2_none : fr0_2.locals.get ⟨mkName 2⟩ = none := by
    change (fr0.locals.insertOnly ⟨mkName 1⟩ ptr1_n).get ⟨mkName 2⟩ = none
    rw [hfr0_locs]; exact main_specMap_get_none_of_not_mem locs1_n ⟨mkName 2⟩ hnot2_1
  iapply (main_polyStmtsWP_storageLive κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr0_2 up
    2 unitId hst2 hres_unit hunit_lay hwf_unit
    (by simpa [fr0_2, fr0_1, hfr0_fn] using hmfn_2) hget2_none)
  iintro %id2 %ba2 ⟨%hpos2, %hal2, %hend2⟩ #Hloc2 Hfrag2
  -- 0.3: Assign 2 ()
  let ptr2_n : ThinPointer (BasicProvenance Unit) := { addr := ba2, provenance := some (id2, ()) }
  let locs2_n := locs1_n.insertOnly ⟨mkName 2⟩ ptr2_n
  let fr0_3 : StackFrame (BasicMem X86_64) :=
    { fr0_2 with locals := fr0_2.locals.insertOnly ⟨mkName 2⟩ ptr2_n, next_stmt := fr0_2.next_stmt + 1 }
  have hval_unit2 : ∀ mSrc,
      ValueInst X86_64 pc.bundle pc.env.prog tbl κ0.monoEnv (.Tuple [] unitId) mSrc →
      ⊢@{IProp GF} LValWP κ0 γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
          { stack := (callers ++ [caller_fr]) ++ [fr0_3], state := .Enabled, unwind_payloads := up }
          mSrc (fun mv mty => iprop(⌜mv = .Tuple [] ∧ mty = r_unit.ty⌝)) := by
    intro mSrc hmSrc
    cases hmSrc with | tuple _ _ _ mTy hrt hvl =>
    cases hvl with | nil =>
    have hres_ty : MiniRust.Poly.resolvePolyTy? X86_64 pc.bundle κ0.monoEnv unitId = .ok r_unit.ty := by
      unfold MiniRust.Poly.resolvePolyTy?
      have hr : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
      simp only [hr, Functor.map, Except.map]
    rw [hres_ty] at hrt; cases hrt
    exact main_lval_unit_tuple κ0 γt γf TermPost tid _ r_unit.ty
  iapply (main_polyStmtsWP_assign_loc_uninit hFuel SemCtxOwnValWf.empty hwide κ0 γt γf TermPost tid
    (callers ++ [caller_fr]) fr0_3 up 2 unitId id2 ba2 hst3 hres_unit hwf_unit
    .fnDef (.Tuple []) rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
    (by rw [hunit_pt]; rfl) (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))
    hfacts_unit.2.1 hfacts_unit.2.2 hval_unit2) $$ Hloc2 Hfrag2
  iintro Hfrag2'
  -- 0.4: StorageLive 3
  let fr0_4 : StackFrame (BasicMem X86_64) := { fr0_3 with next_stmt := fr0_3.next_stmt + 1 }
  have hnot3_2 : ∀ p ∈ locs2_n.entries, p.1 ≠ ⟨mkName 3⟩ :=
    main_specMap_not_mem_insertOnly locs1_n ⟨mkName 2⟩ ⟨mkName 3⟩ ptr2_n (by simp [mkName])
      (main_specMap_not_mem_insertOnly locals0 ⟨mkName 1⟩ ⟨mkName 3⟩ ptr1_n (by simp [mkName]) (hnot0 3 (by decide)))
  have hget3_none : fr0_4.locals.get ⟨mkName 3⟩ = none := by
    change ((fr0.locals.insertOnly ⟨mkName 1⟩ ptr1_n).insertOnly ⟨mkName 2⟩ ptr2_n).get ⟨mkName 3⟩ = none
    rw [hfr0_locs]; exact main_specMap_get_none_of_not_mem locs2_n ⟨mkName 3⟩ hnot3_2
  iapply (main_polyStmtsWP_storageLive_uninit κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr0_4 up
    3 r_ref_unit.ty hst4
    (by simpa [fr0_4, fr0_3, fr0_2, fr0_1, hfr0_fn] using hmfn_3)
    href_unit_lay hwf_ref_unit hget3_none)
  iintro %id3 %ba3 ⟨%hpos3, _hal3, _hend3⟩ Htok3 Hpts3_u
  -- 0.5: Assign 3 (&mut 1)
  let ptr3_n : ThinPointer (BasicProvenance Unit) := { addr := ba3, provenance := some (id3, ()) }
  let locs3_n := locs2_n.insertOnly ⟨mkName 3⟩ ptr3_n
  let fr0_5 : StackFrame (BasicMem X86_64) :=
    { fr0_4 with locals := fr0_4.locals.insertOnly ⟨mkName 3⟩ ptr3_n, next_stmt := fr0_4.next_stmt + 1 }
  have hfr0_5_locs : fr0_5.locals = locs3_n := by
    change ((fr0.locals.insertOnly ⟨mkName 1⟩ ptr1_n).insertOnly ⟨mkName 2⟩ ptr2_n).insertOnly ⟨mkName 3⟩ ptr3_n = locs3_n
    rw [hfr0_locs]
  have hget3_some : fr0_5.locals.get ⟨mkName 3⟩ = some ptr3_n := by
    rw [hfr0_5_locs]; exact main_specMap_get_insertOnly_eq locs2_n ⟨mkName 3⟩ ptr3_n
  icases stackSlotTok_extract_info id3 .Stack ba3 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) $$
    Htok3 with ⟨Htok3, #Hinfo3⟩
  have hloc1_mk : alloc_info (T := X86_64) id1 .Stack ba1 sz0 al0 ⊢@{IProp GF}
      localPlace X86_64 fr0_5 1 id1 ba1 r_unit.ty sz0 al0 := by
    iintro #Hi; unfold localPlace; isplitr
    · ipureintro; refine ⟨by simpa [fr0_5, fr0_4, fr0_3, fr0_2, fr0_1, hfr0_fn] using hmfn_1, ?_⟩
      rw [hfr0_5_locs]
      exact (main_specMap_get_insertOnly_ne locs2_n ⟨mkName 3⟩ ⟨mkName 1⟩ ptr3_n (by decide)).trans
        ((main_specMap_get_insertOnly_ne locs1_n ⟨mkName 2⟩ ⟨mkName 1⟩ ptr2_n (by decide)).trans
          (main_specMap_get_insertOnly_eq locals0 ⟨mkName 1⟩ ptr1_n))
    iexact Hi
  iunfold localPlace at Hloc1
  icases Hloc1 with ⟨_, #Hinfo1⟩
  ihave #Hloc1_5 := hloc1_mk $$ Hinfo1
  iapply (main_polyStmtsWP_assign_addrOf_mut hFuel SemCtxOwnValWf.empty hwide κ0 γt γf TermPost tid
    (callers ++ [caller_fr]) fr0_5 up 3 1 refMutUnitId unitId id3 ba3 r_ref_unit
    id1 ba1 .fnDef hst5 hunit_ref_eq hres_ref_unit hres_unit hwf_ref_unit hunit_lay hunit_pt hunit_inh
    hpos1 hend1 hal1 hunit_sz_inb rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
    (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))
    (by simpa [fr0_5, fr0_4, fr0_3, fr0_2, fr0_1, hfr0_fn] using hmfn_3) hget3_some) $$
    Hinfo3 Hpts3_u Hloc1_5 Hfrag1'
  iintro %ℓ1 #Haddr1 Hfrag1'' Hmut1 #Hinb1 Hpts3
  -- 0.6: StorageLive 4
  let fr0_6 : StackFrame (BasicMem X86_64) := { fr0_5 with next_stmt := fr0_5.next_stmt + 1 }
  have hnot4_3 : ∀ p ∈ locs3_n.entries, p.1 ≠ ⟨mkName 4⟩ :=
    main_specMap_not_mem_insertOnly locs2_n ⟨mkName 3⟩ ⟨mkName 4⟩ ptr3_n (by simp [mkName])
      (main_specMap_not_mem_insertOnly locs1_n ⟨mkName 2⟩ ⟨mkName 4⟩ ptr2_n (by simp [mkName])
        (main_specMap_not_mem_insertOnly locals0 ⟨mkName 1⟩ ⟨mkName 4⟩ ptr1_n (by simp [mkName]) (hnot0 4 (by decide))))
  have hget4_none : fr0_6.locals.get ⟨mkName 4⟩ = none := by
    change fr0_5.locals.get ⟨mkName 4⟩ = none; rw [hfr0_5_locs]
    exact main_specMap_get_none_of_not_mem locs3_n ⟨mkName 4⟩ hnot4_3
  iapply (main_polyStmtsWP_storageLive_uninit κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr0_6 up
    4 r_ref_unit.ty hst6
    (by simpa [fr0_6, fr0_5, fr0_4, fr0_3, fr0_2, fr0_1, hfr0_fn] using hmfn_4)
    href_unit_lay hwf_ref_unit hget4_none)
  iintro %id4 %ba4 ⟨%hpos4, _hal4, _hend4⟩ Htok4 Hpts4_u
  -- 0.7: Assign 4 (&mut 2)
  let ptr4_n : ThinPointer (BasicProvenance Unit) := { addr := ba4, provenance := some (id4, ()) }
  let locs4_n := locs3_n.insertOnly ⟨mkName 4⟩ ptr4_n
  let fr0_7 : StackFrame (BasicMem X86_64) :=
    { fr0_6 with locals := fr0_6.locals.insertOnly ⟨mkName 4⟩ ptr4_n, next_stmt := fr0_6.next_stmt + 1 }
  have hfr0_7_locs : fr0_7.locals = locs4_n := by
    change fr0_5.locals.insertOnly ⟨mkName 4⟩ ptr4_n = locs4_n; rw [hfr0_5_locs]
  have hget4_some : fr0_7.locals.get ⟨mkName 4⟩ = some ptr4_n := by
    rw [hfr0_7_locs]; exact main_specMap_get_insertOnly_eq locs3_n ⟨mkName 4⟩ ptr4_n
  icases stackSlotTok_extract_info id4 .Stack ba4 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) $$
    Htok4 with ⟨Htok4, #Hinfo4⟩
  have hloc2_mk : alloc_info (T := X86_64) id2 .Stack ba2 sz0 al0 ⊢@{IProp GF}
      localPlace X86_64 fr0_7 2 id2 ba2 r_unit.ty sz0 al0 := by
    iintro #Hi; unfold localPlace; isplitr
    · ipureintro; refine ⟨by simpa [fr0_7, fr0_6, fr0_5, fr0_4, fr0_3, fr0_2, fr0_1, hfr0_fn] using hmfn_2, ?_⟩
      rw [hfr0_7_locs]
      exact (main_specMap_get_insertOnly_ne locs3_n ⟨mkName 4⟩ ⟨mkName 2⟩ ptr4_n (by decide)).trans
        ((main_specMap_get_insertOnly_ne locs2_n ⟨mkName 3⟩ ⟨mkName 2⟩ ptr3_n (by decide)).trans
          (main_specMap_get_insertOnly_eq locs1_n ⟨mkName 2⟩ ptr2_n))
    iexact Hi
  iunfold localPlace at Hloc2
  icases Hloc2 with ⟨_, #Hinfo2⟩
  ihave #Hloc2_7 := hloc2_mk $$ Hinfo2
  iapply (main_polyStmtsWP_assign_addrOf_mut hFuel SemCtxOwnValWf.empty hwide κ0 γt γf TermPost tid
    (callers ++ [caller_fr]) fr0_7 up 4 2 refMutUnitId unitId id4 ba4 r_ref_unit
    id2 ba2 .fnDef hst7 hunit_ref_eq hres_ref_unit hres_unit hwf_ref_unit hunit_lay hunit_pt hunit_inh
    hpos2 hend2 hal2 hunit_sz_inb rfl rfl (by simp [LLBCVal.hasNoOuterUnsafeCell])
    (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))
    (by simpa [fr0_7, fr0_6, fr0_5, fr0_4, fr0_3, fr0_2, fr0_1, hfr0_fn] using hmfn_4) hget4_some) $$
    Hinfo4 Hpts4_u Hloc2_7 Hfrag2'
  iintro %ℓ2 #Haddr2 Hfrag2'' Hmut2 #Hinb2 Hpts4
  -- 0.8: StorageLive 5
  let fr0_8 : StackFrame (BasicMem X86_64) := { fr0_7 with next_stmt := fr0_7.next_stmt + 1 }
  have hnot5_4 : ∀ p ∈ locs4_n.entries, p.1 ≠ ⟨mkName 5⟩ :=
    main_specMap_not_mem_insertOnly locs3_n ⟨mkName 4⟩ ⟨mkName 5⟩ ptr4_n (by simp [mkName])
      (main_specMap_not_mem_insertOnly locs2_n ⟨mkName 3⟩ ⟨mkName 5⟩ ptr3_n (by simp [mkName])
        (main_specMap_not_mem_insertOnly locs1_n ⟨mkName 2⟩ ⟨mkName 5⟩ ptr2_n (by simp [mkName])
          (main_specMap_not_mem_insertOnly locals0 ⟨mkName 1⟩ ⟨mkName 5⟩ ptr1_n (by simp [mkName]) (hnot0 5 (by decide)))))
  have hget5_none : fr0_8.locals.get ⟨mkName 5⟩ = none := by
    change fr0_7.locals.get ⟨mkName 5⟩ = none; rw [hfr0_7_locs]
    exact main_specMap_get_none_of_not_mem locs4_n ⟨mkName 5⟩ hnot5_4
  iapply (main_polyStmtsWP_storageLive_uninit κ0 γt γf TermPost tid (callers ++ [caller_fr]) fr0_8 up
    5 r_unit.ty hst8
    (by simpa [fr0_8, fr0_7, fr0_6, fr0_5, fr0_4, fr0_3, fr0_2, fr0_1, hfr0_fn] using hmfn_5)
    hunit_lay hwf_unit hget5_none)
  iintro %id5 %ba5 ⟨%hpos5, _hal5, _hend5⟩ Htok5 Hpts5_u
  unfold PolyStmtsWP
  iexists id1, id2, id3, id4, id5, ba1, ba2, ba3, ba4, ba5, ℓ1, ℓ2
  isplitr
  · ipureintro; refine ⟨hpos1, hal1, hend1, hpos2, hal2, hend2, hpos3, hpos4, hpos5, ?_⟩
    dsimp only [th0_end_fn, fr0_end_fn, fr0_8, fr0_7, fr0_6, fr0_5, fr0_4, fr0_3, fr0_2, fr0_1,
      ptr1_n, ptr2_n, ptr3_n, ptr4_n]
    rw [hfr0_locs]
    simp [List.append_assoc]
  iframe Htok0 Hpts0_u Hcaller_u Htok5 Hpts5_u Htok4 Hpts4 Htok3 Hpts3
    Hfrag1'' Hinfo1 Haddr1 Hmut1 Hinb1 Hfrag2'' Hinfo2 Haddr2 Hmut2 Hinb2 Hpost_ret

/-- **Verified Specification of `mainPolyFun`** (`swap<()>` + `swap<Pair>` + `match_option<u32>`):
    Proves `⊢ lfn_spec pc TermPost mainFn mainSpec` once and for all for ANY `ProgCtx` / `LayoutOracle`
    by composing `main_block0_wp` → `main_block1_wp` → `main_block2_wp` → `main_block3_wp`, using
    `swap_inst_zst`, `swap_inst_pair`, and `main_inst_matchOpt_u32` with zero body re-verification! -/
theorem main_spec_verified
    {pc : ProgCtx X86_64} {tbl : MonoTables}
    (hpoly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes)
    (hadts : pc.bundle.adts = swapShowcaseBundle.adts)
    (hwide : Target.WidePtrWf X86_64)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hInit : pc.env.prog.InitOk X86_64 = true)
    (TermPost : TerminationInfo → IProp GF)
    (mainFn : Function)
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl mainPolyFun
      { tyArgs := [], constArgs := [], traitArgs := [] } mainFn)
    (hinst_swap : ∀ (κ : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF))) (fnName : FnName) (func : Function),
      EnvDynKeysNorm κ.monoEnv →
      tbl.fnOfKey { funId := swapFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl swapPolyFun κ.monoEnv func)
    (hinst_opt : ∀ (κ : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF))) (fnName : FnName) (func : Function),
      EnvDynKeysNorm κ.monoEnv →
      tbl.fnOfKey { funId := matchOptFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl matchOptPolyFun κ.monoEnv func)
    (hfn_ptrs : ∀ {fnName func}, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr) :
    ⊢@{IProp GF} lfn_spec pc TermPost mainFn (mainSpec (GF := GF)) := by
  let κ0 : InstCtx X86_64 GF pc (SemCtx.empty (GF := GF)) := InstCtx.empty
  have hstd0 : StandardFunInst X86_64 pc.bundle pc.env.prog tbl mainPolyFun κ0.monoEnv mainFn := hstd
  iapply (lfn_spec_of_StandardFunInst κ0 TermPost tbl mainPolyFun mainFn mainSpec emp hstd0 ?_)
  · intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
      callee_ret_ty st up
    iintro ⟨%hst, %hret_ty_get, %hfn_eq, %hpop_eq, %hblk_eq, %hstmt_eq, _, %hperm, %hlen_args, %hlen_aptrs, _⟩
      _ _ Hret _ Hcaller_u Hpost_ret
    subst hst
    dsimp [mainPolyFun] at hret_ty_get hblk_eq hperm hlen_args
    have hargs_nil : args = [] := List.eq_nil_of_length_eq_zero hlen_args.symm
    have haptrs_nil : arg_ptrs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen_aptrs, hargs_nil]; rfl)
    subst hargs_nil haptrs_nil
    have hloc_entries : callee_fr.locals.entries = [(⟨mkName 0⟩, ret_ptr)] := List.perm_singleton.mp hperm
    iunfold live_frame_ret_pts at Hret
    icases Hret with ⟨%id0, %sz0, %al0, %⟨_, hret_prov, hret_pos, hret_al, hret_lay, _⟩, Htok0, Hpts0_u⟩
    obtain ⟨r_unit, hres_unit, hunit_ty, _⟩ := swap_resolvePoly?_unitId hpoly κ0
    obtain ⟨r_0, hres_0, hmfn_0⟩ := hstd0.locals_ok 0 unitId (by simp [mainPolyFun])
    have hr0_eq : r_0 = r_unit := by
      have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_0 := hres_0
      have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
      rw [h1] at h0; exact (Except.ok.inj h0).symm
    rw [hr0_eq] at hmfn_0
    have hret_ty_eq : callee_ret_ty = r_unit.ty := by
      rw [hret_ty_get] at hmfn_0; exact Option.some.inj hmfn_0
    subst hret_ty_eq
    iapply (main_block0_wp hpoly hadts hwide hFuel hInit κ0 γt γf TermPost tid callers caller_fr callee_fr
      up nb ub caller_ret_ptr ret_ptr mainFn hstd0 rfl rfl rfl hinst_swap hinst_opt hfn_ptrs
      hfn_eq hpop_eq hblk_eq hstmt_eq callee_fr.locals hloc_entries rfl id0 sz0 al0
      hret_prov hret_pos hret_al hres_unit hunit_ty hret_lay)
    iframe Htok0 Hpts0_u Hcaller_u Hpost_ret
  itrivial

end Part3MainAndAdequacy

/-! ## Section 6: Universal-Oracle Adequacy & Non-Empty Concrete Layout Oracle Witnesses -/

section UniversalOracleAdequacyAndWitnesses

/-- **Universal-Oracle End-to-End I/O Adequacy (`SafeStepsIO`)** for `swapShowcaseBundle`:
    Given ANY layout oracle `oracle : LayoutOracle` and ANY compiled `prog : Program`
    produced by `monomorphizeWithOracle? X86_64 swapShowcaseBundle oracle = .ok prog`,
    executing `Machine.new (BasicMem X86_64) prog () .Stdout .Stderr` safely reaches
    `Machine.TermOkModLeakAndDeadlock`.

    Wired directly through `LLBC.llbc_poly_verify_io_universal_oracle_closed`, consuming the
    provided `∀ fnName func, prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr`
    hypothesis together with `main_spec_verified`. -/
private theorem swapShowcase_bundlePolyTysWf_fresh (oracle : LayoutOracle) (prog : Program) :
    BundlePolyTysWf X86_64 prog { swapShowcaseBundle with oracle }.withFreshClosures := by
  have h := swapShowcase_bundlePolyTysWf oracle prog
  refine ⟨h.target_wf, h.int_wf, h.dyn_trait_wf, h.vtable_ptr_wf, h.adt_vtable_wf, ?_⟩
  intro base pat hpat
  exact False.elim (by
    change PolyTyDef.Pattern base (some pat) ∈ swapShowcaseBundle.polyTypes.toList at hpat
    have hpat' : PolyTyDef.Pattern base (some pat) ∈ [
        .TypeVar 0 0, .Ref .Mutable 0, .FnDef, .Int scU32Int, .Ref .Mutable 2,
        .Adt pairDeclId [] [] [], .Ref .Mutable 5, .Adt optDeclId [0] [] [],
        .Ref .Mutable 7, .Adt optDeclId [3] [] [], .Ref .Mutable 9] := hpat
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hpat'
    rcases hpat' with h | h | h | h | h | h | h | h | h | h | h <;> cases h)

private theorem resolvePoly?_fresh_ge11 (oracle : LayoutOracle) (env : MonoEnv)
    (allowPo : Bool) (id m : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle }.withFreshClosures
        env (id + 11) allowPo (m + 1) nst nnt =
      .error s!"invalid PolyTyId {id + 11}" := by
  unfold MiniRust.Poly.resolvePoly?
  have hget : getPolyTy? { swapShowcaseBundle with oracle }.withFreshClosures (id + 11) =
      Except.error s!"invalid PolyTyId {id + 11}" := by
    unfold getPolyTy?
    have hlt : ¬(id + 11 < ({ swapShowcaseBundle with oracle }.withFreshClosures : PolyBundle).polyTypes.size) := by
      change ¬(id + 11 < 11); omega
    simp [hlt]; rfl
  rw [hget]; rfl

private theorem resolvePoly?_fresh_0_succ (o : LayoutOracle) (env : MonoEnv) (a : Bool) (k : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o }.withFreshClosures env 0 a (k + 1) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o }.withFreshClosures env 0 a 1 nst nnt := by
  unfold MiniRust.Poly.resolvePoly?
  have hget : getPolyTy? { swapShowcaseBundle with oracle := o }.withFreshClosures 0 = Except.ok (.TypeVar 0 0) := rfl
  rw [hget]; rfl

private theorem resolvePoly?_fresh_2_succ (o : LayoutOracle) (env : MonoEnv) (a : Bool) (k : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o }.withFreshClosures env 2 a (k + 1) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o }.withFreshClosures env 2 a 1 nst nnt := by
  unfold MiniRust.Poly.resolvePoly?
  have hget : getPolyTy? { swapShowcaseBundle with oracle := o }.withFreshClosures 2 = Except.ok .FnDef := rfl
  rw [hget]; rfl

private theorem resolvePoly?_fresh_3_succ (o : LayoutOracle) (env : MonoEnv) (a : Bool) (k : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o }.withFreshClosures env 3 a (k + 1) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o }.withFreshClosures env 3 a 1 nst nnt := by
  unfold MiniRust.Poly.resolvePoly?
  have hget : getPolyTy? { swapShowcaseBundle with oracle := o }.withFreshClosures 3 = Except.ok (.Int scU32Int) := rfl
  rw [hget]; rfl

private theorem fresh_bind_ok_early {ε α β : Type} (a : α) (f : α → Except ε β) :
    Except.bind (Except.ok a) f = f a := rfl

private theorem fresh_err_ne_ok {α : Type} {β : Prop} {e : String} {r : α}
    (h : (Except.error e : Except String α) = Except.ok r) : β :=
  nomatch h

private theorem fresh_opt_eq_none_of_forall {α : Type} {o : Option α}
    (h : ∀ a, o = some a → False) : o = none := by
  cases o with
  | none => rfl
  | some a => exact False.elim (h a rfl)

private theorem fresh_match_ok_elim {α β : Type} {x : Except String α}
    {k : α → Except String β} {r : β}
    (h : (match x with | Except.error err => Except.error err | Except.ok v => k v) = Except.ok r) :
    ∃ a, x = Except.ok a := by
  cases x with
  | error _ => dsimp only at h; exact fresh_err_ne_ok h
  | ok a => exact ⟨a, rfl⟩

private theorem fresh_except_bind_eq_of_isError {α β : Type} {x : Except String α}
    {k1 k2 : α → Except String β} (herr : ∀ v, x ≠ Except.ok v) :
    Except.bind x k1 = Except.bind x k2 := by
  cases x with
  | error _ => rfl
  | ok v => exact False.elim (herr v rfl)

private theorem fresh_forIn_one_unit {α : Type} {x : α}
    {f : α → PUnit → Except String (ForInStep PUnit)}
    (hx : f x PUnit.unit = Except.ok (ForInStep.yield PUnit.unit)) :
    forIn [x] PUnit.unit f = Except.ok PUnit.unit := by
  simp only [List.forIn_cons, List.forIn_nil, hx, bind, Except.bind, Pure.pure, Except.pure]

private theorem fresh_forIn_two_unit {α : Type} {x y : α}
    {f : α → PUnit → Except String (ForInStep PUnit)}
    (hx : f x PUnit.unit = Except.ok (ForInStep.yield PUnit.unit))
    (hy : f y PUnit.unit = Except.ok (ForInStep.yield PUnit.unit)) :
    forIn [x, y] PUnit.unit f = Except.ok PUnit.unit := by
  simp only [List.forIn_cons, List.forIn_nil, hx, hy, bind, Except.bind, Pure.pure, Except.pure]

private theorem fresh_bind_pure_right {ε α : Type} (m : Except ε α) :
    Except.bind m Except.ok = m := by
  cases m <;> rfl

private theorem fresh_forIn_pair_poTree (b : PolyBundle) (subEnv : MonoEnv) (k : Nat)
    (h3 : MiniRust.Poly.resolvePoly? X86_64 b subEnv 3 false (k + 1) true false =
          MiniRust.Poly.resolvePoly? X86_64 b subEnv 3 false 1 true false) :
    (do
      let mut fTrees : List PointeeOnlyTree := []
      for f in [u32Id, u32Id] do
        let ft := match MiniRust.Poly.resolvePoly? X86_64 b subEnv f false (k + 1) true false with
          | .ok rf => rf.poTree
          | .error _ => .pointeeOnly
        fTrees := fTrees ++ [ft]
      return fTrees : Except String (List PointeeOnlyTree)) =
    (do
      let mut fTrees : List PointeeOnlyTree := []
      for f in [u32Id, u32Id] do
        let ft := match MiniRust.Poly.resolvePoly? X86_64 b subEnv f false 1 true false with
          | .ok rf => rf.poTree
          | .error _ => .pointeeOnly
        fTrees := fTrees ++ [ft]
      return fTrees) := by
  simp only [List.forIn_cons, List.forIn_nil, u32Id, h3]

private theorem fresh_forIn_opt_poTree (b : PolyBundle) (subEnv : MonoEnv) (k : Nat)
    (h0 : MiniRust.Poly.resolvePoly? X86_64 b subEnv 0 false (k + 1) true false =
          MiniRust.Poly.resolvePoly? X86_64 b subEnv 0 false 1 true false) :
    (do
      let mut vTrees : List (Int × List PointeeOnlyTree) := []
      for (_, disc, vfs) in [(("None" : String), (0 : Int), ([] : List PolyTyId)), ("Some", 1, [tv0Id])] do
        let mut fTrees : List PointeeOnlyTree := []
        for f in vfs do
          let ft := match MiniRust.Poly.resolvePoly? X86_64 b subEnv f false (k + 1) true false with
            | .ok rf => rf.poTree
            | .error _ => .pointeeOnly
          fTrees := fTrees ++ [ft]
        vTrees := vTrees ++ [(disc, fTrees)]
      return vTrees : Except String (List (Int × List PointeeOnlyTree))) =
    (do
      let mut vTrees : List (Int × List PointeeOnlyTree) := []
      for (_, disc, vfs) in [(("None" : String), (0 : Int), ([] : List PolyTyId)), ("Some", 1, [tv0Id])] do
        let mut fTrees : List PointeeOnlyTree := []
        for f in vfs do
          let ft := match MiniRust.Poly.resolvePoly? X86_64 b subEnv f false 1 true false with
            | .ok rf => rf.poTree
            | .error _ => .pointeeOnly
          fTrees := fTrees ++ [ft]
        vTrees := vTrees ++ [(disc, fTrees)]
      return vTrees) := by
  simp only [List.forIn_cons, List.forIn_nil, tv0Id, h0]

private theorem resolvePoly?_fresh_5_succ (o : LayoutOracle) (env : MonoEnv) (a : Bool) (k : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o }.withFreshClosures env 5 a (k + 2) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o }.withFreshClosures env 5 a 2 nst nnt := by
  let b := { swapShowcaseBundle with oracle := o }.withFreshClosures
  unfold MiniRust.Poly.resolvePoly?
  have hget : getPolyTy? b 5 = Except.ok (.Adt pairDeclId [] [] []) := rfl
  have hadt : findAdt? b pairDeclId = Except.ok pairAdtDecl := rfl
  have hpair_def : pairAdtDecl =
      { id := pairDeclId, name := "Pair", numTypeVars := 0, numConstVars := 0, numTraitClauses := 0,
        isUnsafeCell := false, isBox := false, kind := .Struct [u32Id, u32Id] } := rfl
  rw [hget]; dsimp only [bind, Pure.pure, Except.pure]; simp only [fresh_bind_ok_early]
  rw [hadt, hpair_def]
  simp only [fresh_bind_ok_early, List.zipIdx_nil, List.forIn_nil]
  dsimp only [bind, Pure.pure, Except.pure]
  simp only [fresh_bind_ok_early]
  dsimp only [List.map]
  cases b.oracle.lookup? pairDeclId [] [] [] [] []
      (normNicheTrees []) (normDynAssocs []) (normDynAssocArgKeysList []) [] [] (normRawMarkers []) with
  | some entry =>
    have hunp : (Bool.and (Bool.and (!false) (!false))
        (Bool.or (Bool.or (PolyUnpinRule.Structural == .Unknown) (PolyUnpinRule.Structural == .Unknown))
          (Bool.and (!false) (PolyUnpinRule.Structural == .Unknown))) = true) = False := by decide
    simp only [hunp, ↓reduceIte]
    cases Bool.and entry.pointeeOnly (!a)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases entry.pointeeInfo
      · rfl
      · cases nst
        · rfl
        · cases entry.pointeeOnly
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            split
            · have hnot_op : (Bool.and (Bool.or false false)
                  (PolyAdtKind.Struct [u32Id, u32Id] == PolyAdtKind.Opaque) = true) = False := by decide
              simp only [hnot_op, ↓reduceIte]
              have hp_po := fresh_forIn_pair_poTree b
                { tyArgs := [], constArgs := [], traitArgs := [],
                  traitArgParents := if (!(normTraitArgParents []).isEmpty) = true then normTraitArgParents [] else entry.resolvedTraitArgWitnesses }
                k (resolvePoly?_fresh_3_succ o _ false k true false)
              dsimp only [bind, Pure.pure, Except.pure] at hp_po ⊢
              simp only [fresh_bind_pure_right] at hp_po
              exact congrArg (fun res => Except.bind res _) hp_po
            · rfl
          · rfl
    · rfl
  | none =>
    dsimp only [Except.bind]
    have hu32 : (match MiniRust.Poly.resolvePoly? X86_64 b
        { tyArgs := [], constArgs := [], traitArgs := [], traitArgParents := normTraitArgParents [] }
        u32Id false (k + 1) false false with
        | .error err =>
          if Bool.or (err.startsWith "out-of-scope: dyn-assoc-trait-bound:")
              (err.startsWith "out-of-scope: custom-box-allocator:") = true then
            do (throw err : Except String PUnit); Pure.pure (ForInStep.yield PUnit.unit)
          else Pure.pure (ForInStep.yield PUnit.unit)
        | _ => Except.ok (ForInStep.yield PUnit.unit)) = .ok (.yield ()) := by
      unfold MiniRust.Poly.resolvePoly?
      have hg3 : getPolyTy? b u32Id = Except.ok (.Int scU32Int) := rfl
      rw [hg3]; rfl
    dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hu32 ⊢
    rw [fresh_forIn_two_unit hu32 hu32]
    dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [ite_self]; rfl

private theorem resolvePoly?_fresh_7_succ (o : LayoutOracle) (env : MonoEnv) (a : Bool) (k : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o }.withFreshClosures env 7 a (k + 2) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o }.withFreshClosures env 7 a 2 nst nnt := by
  let b := { swapShowcaseBundle with oracle := o }.withFreshClosures
  unfold MiniRust.Poly.resolvePoly?
  have hget : getPolyTy? b 7 = Except.ok (.Adt optDeclId [0] [] []) := rfl
  have hadt : findAdt? b optDeclId = Except.ok optAdtDecl := rfl
  have hopt_def : optAdtDecl =
      { id := optDeclId, name := "MyOption", numTypeVars := 1, numConstVars := 0, numTraitClauses := 0,
        isUnsafeCell := false, isBox := false, kind := .Enum [("None", 0, []), ("Some", 1, [tv0Id])] } := rfl
  rw [hget]; dsimp only [bind, Pure.pure, Except.pure]; simp only [fresh_bind_ok_early]
  rw [hadt]
  simp only [fresh_bind_ok_early, List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil]
  have h0_k (c d e : Bool) := resolvePoly?_fresh_0_succ o env c k d e
  dsimp only [bind, Pure.pure, Except.pure] at h0_k
  rw [h0_k]
  cases MiniRust.Poly.resolvePoly? X86_64 b env 0
      (Bool.or a (!adtUsesTypeVarByValue b optAdtDecl 0)) 1
      (Bool.and (Bool.and nst b.hasPointeeOnly)
        (adtUsesTypeVarByValue b optAdtDecl 0 64 true)) true with
  | error err =>
    apply fresh_except_bind_eq_of_isError
    intro v hv
    dsimp only [bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hv
    split at hv
    · exact fresh_err_ne_ok hv
    · rename_i step hstep
      split at hstep
      · split at hstep <;> exact fresh_err_ne_ok hstep
      · exact fresh_err_ne_ok hstep
  | ok r0 =>
    rw [hopt_def]
    dsimp only [bind, Pure.pure, Except.pure]
    simp only [fresh_bind_ok_early]
    dsimp only [List.nil_append, List.map]
    cases b.oracle.lookup? optDeclId [r0.ty] [] [r0.pointee] [] [r0.isPointeeOnly]
        (normNicheTrees [r0.nicheTree]) (normDynAssocs [r0.dynAssocs])
        (normDynAssocArgKeysList [r0.dynAssocArgKeys]) [r0.dynAssocValKeys]
        [r0.nominalKey] (normRawMarkers [r0.rawMarkersOpt]) with
    | some entry =>
      have hunp : (Bool.and (Bool.and (!false) (!false))
          (Bool.or (Bool.or (PolyUnpinRule.Structural == .Unknown) (PolyUnpinRule.Structural == .Unknown))
            (Bool.and (!false) (PolyUnpinRule.Structural == .Unknown))) = true) = False := by decide
      simp only [hunp, ↓reduceIte]
      cases Bool.and entry.pointeeOnly (!a)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases entry.pointeeInfo
        · rfl
        · cases nst
          · rfl
          · cases entry.pointeeOnly
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              split
              · have hnot_op : (Bool.and (Bool.or false false)
                    (PolyAdtKind.Enum [("None", 0, []), ("Some", 1, [tv0Id])] == PolyAdtKind.Opaque) = true) = False := by
                  decide
                simp only [hnot_op, ↓reduceIte]
                have htv_po := fresh_forIn_opt_poTree b
                  { tyArgs := [r0], constArgs := [], traitArgs := [],
                    traitArgParents := if (!(normTraitArgParents []).isEmpty) = true then normTraitArgParents [] else entry.resolvedTraitArgWitnesses }
                  k (resolvePoly?_fresh_0_succ o _ false k true false)
                dsimp only [bind, Pure.pure, Except.pure] at htv_po ⊢
                simp only [fresh_bind_pure_right] at htv_po
                exact congrArg (fun res => Except.bind res _) htv_po
              · rfl
            · rfl
      · rfl
    | none =>
      dsimp only [Except.bind]
      have htv0 : (match MiniRust.Poly.resolvePoly? X86_64 b
          { tyArgs := [r0], constArgs := [], traitArgs := [], traitArgParents := normTraitArgParents [] }
          tv0Id false (k + 1) false false with
          | .error err =>
            if Bool.or (err.startsWith "out-of-scope: dyn-assoc-trait-bound:")
                (err.startsWith "out-of-scope: custom-box-allocator:") = true then
              do (throw err : Except String PUnit); Pure.pure (ForInStep.yield PUnit.unit)
            else Pure.pure (ForInStep.yield PUnit.unit)
          | _ => Except.ok (ForInStep.yield PUnit.unit)) = .ok (.yield ()) := by
        unfold MiniRust.Poly.resolvePoly?
        have hgtv : getPolyTy? b tv0Id = Except.ok (.TypeVar 0 0) := rfl
        rw [hgtv]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
        have hg0 : ([r0] : List ResolvedTy)[0]? = some r0 := rfl
        rw [hg0]; dsimp only
        cases r0.isPointeeOnly
        · rfl
        · simp only [Bool.and_true, Bool.not_false, ↓reduceIte]
          dsimp only [throw, throwThe, MonadExceptOf.throw]; cbv
      dsimp only [bind, Except.bind, Pure.pure, Except.pure,
        List.foldl_cons, List.foldl_nil, List.nil_append] at htv0 ⊢
      rw [fresh_forIn_one_unit htv0]
      dsimp only [bind, Except.bind, Pure.pure, Except.pure]
      rw [ite_self]; rfl

private theorem resolvePoly?_fresh_9_succ (o : LayoutOracle) (env : MonoEnv) (a : Bool) (k : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o }.withFreshClosures env 9 a (k + 2) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle := o }.withFreshClosures env 9 a 2 nst nnt := by
  let b := { swapShowcaseBundle with oracle := o }.withFreshClosures
  unfold MiniRust.Poly.resolvePoly?
  have hget : getPolyTy? b 9 = Except.ok (.Adt optDeclId [3] [] []) := rfl
  have hadt : findAdt? b optDeclId = Except.ok optAdtDecl := rfl
  have hopt_def : optAdtDecl =
      { id := optDeclId, name := "MyOption", numTypeVars := 1, numConstVars := 0, numTraitClauses := 0,
        isUnsafeCell := false, isBox := false, kind := .Enum [("None", 0, []), ("Some", 1, [tv0Id])] } := rfl
  rw [hget]; dsimp only [bind, Pure.pure, Except.pure]; simp only [fresh_bind_ok_early]
  rw [hadt]
  simp only [fresh_bind_ok_early, List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil]
  have h3_k (c d e : Bool) := resolvePoly?_fresh_3_succ o env c k d e
  dsimp only [bind, Pure.pure, Except.pure] at h3_k
  rw [h3_k]
  cases h3 : MiniRust.Poly.resolvePoly? X86_64 b env 3
      (Bool.or a (!adtUsesTypeVarByValue b optAdtDecl 0)) 1
      (Bool.and (Bool.and nst b.hasPointeeOnly)
        (adtUsesTypeVarByValue b optAdtDecl 0 64 true)) true with
  | error err =>
    exfalso; unfold MiniRust.Poly.resolvePoly? at h3
    have hg3 : getPolyTy? b 3 = Except.ok (.Int scU32Int) := rfl
    rw [hg3] at h3; cases h3
  | ok r3 =>
    have hr3_po : r3.isPointeeOnly = false := by
      unfold MiniRust.Poly.resolvePoly? at h3
      have hg3 : getPolyTy? b 3 = Except.ok (.Int scU32Int) := rfl
      rw [hg3] at h3; cases h3; rfl
    rw [hopt_def]
    dsimp only [bind, Pure.pure, Except.pure]
    simp only [fresh_bind_ok_early]
    dsimp only [List.nil_append, List.map]
    cases b.oracle.lookup? optDeclId [r3.ty] [] [r3.pointee] [] [r3.isPointeeOnly]
        (normNicheTrees [r3.nicheTree]) (normDynAssocs [r3.dynAssocs])
        (normDynAssocArgKeysList [r3.dynAssocArgKeys]) [r3.dynAssocValKeys]
        [r3.nominalKey] (normRawMarkers [r3.rawMarkersOpt]) with
    | some entry =>
      have hunp : (Bool.and (Bool.and (!false) (!false))
          (Bool.or (Bool.or (PolyUnpinRule.Structural == .Unknown) (PolyUnpinRule.Structural == .Unknown))
            (Bool.and (!false) (PolyUnpinRule.Structural == .Unknown))) = true) = False := by decide
      simp only [hunp, ↓reduceIte]
      cases Bool.and entry.pointeeOnly (!a)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases entry.pointeeInfo
        · rfl
        · cases nst
          · rfl
          · cases entry.pointeeOnly
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              split
              · have hnot_op : (Bool.and (Bool.or false false)
                    (PolyAdtKind.Enum [("None", 0, []), ("Some", 1, [tv0Id])] == PolyAdtKind.Opaque) = true) = False := by
                  decide
                simp only [hnot_op, ↓reduceIte]
                have htv_po := fresh_forIn_opt_poTree b
                  { tyArgs := [r3], constArgs := [], traitArgs := [],
                    traitArgParents := if (!(normTraitArgParents []).isEmpty) = true then normTraitArgParents [] else entry.resolvedTraitArgWitnesses }
                  k (resolvePoly?_fresh_0_succ o _ false k true false)
                dsimp only [bind, Pure.pure, Except.pure] at htv_po ⊢
                simp only [fresh_bind_pure_right] at htv_po
                exact congrArg (fun res => Except.bind res _) htv_po
              · rfl
            · rfl
      · rfl
    | none =>
      dsimp only [Except.bind]
      have htv0 : (match MiniRust.Poly.resolvePoly? X86_64 b
          { tyArgs := [r3], constArgs := [], traitArgs := [], traitArgParents := normTraitArgParents [] }
          tv0Id false (k + 1) false false with
          | .error err =>
            if Bool.or (err.startsWith "out-of-scope: dyn-assoc-trait-bound:")
                (err.startsWith "out-of-scope: custom-box-allocator:") = true then
              do (throw err : Except String PUnit); Pure.pure (ForInStep.yield PUnit.unit)
            else Pure.pure (ForInStep.yield PUnit.unit)
          | _ => Except.ok (ForInStep.yield PUnit.unit)) = .ok (.yield ()) := by
        unfold MiniRust.Poly.resolvePoly?
        have hgtv : getPolyTy? b tv0Id = Except.ok (.TypeVar 0 0) := rfl
        rw [hgtv]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
        have hg0 : ([r3] : List ResolvedTy)[0]? = some r3 := rfl
        rw [hg0]; dsimp only
        rw [hr3_po]; rfl
      dsimp only [bind, Except.bind, Pure.pure, Except.pure,
        List.foldl_cons, List.foldl_nil, List.nil_append] at htv0 ⊢
      rw [fresh_forIn_one_unit htv0]
      dsimp only [bind, Except.bind, Pure.pure, Except.pure]
      rw [ite_self]; rfl

private theorem resolvePoly?_step_fresh_oracle (oracle : LayoutOracle) (env : MonoEnv)
    (allowPo : Bool) (id m : Nat) (nst nnt : Bool) :
    MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle }.withFreshClosures env id allowPo (m + 5) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 { swapShowcaseBundle with oracle }.withFreshClosures env id allowPo 5 nst nnt := by
  let b := { swapShowcaseBundle with oracle }.withFreshClosures
  match id with
  | 0 => exact (resolvePoly?_fresh_0_succ oracle env allowPo (m + 4) nst nnt).trans (resolvePoly?_fresh_0_succ oracle env allowPo 4 nst nnt).symm
  | 2 => exact (resolvePoly?_fresh_2_succ oracle env allowPo (m + 4) nst nnt).trans (resolvePoly?_fresh_2_succ oracle env allowPo 4 nst nnt).symm
  | 3 => exact (resolvePoly?_fresh_3_succ oracle env allowPo (m + 4) nst nnt).trans (resolvePoly?_fresh_3_succ oracle env allowPo 4 nst nnt).symm
  | 5 => exact (resolvePoly?_fresh_5_succ oracle env allowPo (m + 3) nst nnt).trans (resolvePoly?_fresh_5_succ oracle env allowPo 3 nst nnt).symm
  | 7 => exact (resolvePoly?_fresh_7_succ oracle env allowPo (m + 3) nst nnt).trans (resolvePoly?_fresh_7_succ oracle env allowPo 3 nst nnt).symm
  | 9 => exact (resolvePoly?_fresh_9_succ oracle env allowPo (m + 3) nst nnt).trans (resolvePoly?_fresh_9_succ oracle env allowPo 3 nst nnt).symm
  | 1 =>
    unfold MiniRust.Poly.resolvePoly?
    have hget : getPolyTy? b 1 = Except.ok (.Ref .Mutable 0) := rfl
    rw [hget]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [resolvePoly?_fresh_0_succ oracle env true (m + 3) false false, resolvePoly?_fresh_0_succ oracle env true 3 false false]
  | 4 =>
    unfold MiniRust.Poly.resolvePoly?
    have hget : getPolyTy? b 4 = Except.ok (.Ref .Mutable 2) := rfl
    rw [hget]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [resolvePoly?_fresh_2_succ oracle env true (m + 3) false false, resolvePoly?_fresh_2_succ oracle env true 3 false false]
  | 6 =>
    unfold MiniRust.Poly.resolvePoly?
    have hget : getPolyTy? b 6 = Except.ok (.Ref .Mutable 5) := rfl
    rw [hget]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [resolvePoly?_fresh_5_succ oracle env true (m + 2) false false, resolvePoly?_fresh_5_succ oracle env true 2 false false]
  | 8 =>
    unfold MiniRust.Poly.resolvePoly?
    have hget : getPolyTy? b 8 = Except.ok (.Ref .Mutable 7) := rfl
    rw [hget]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [resolvePoly?_fresh_7_succ oracle env true (m + 2) false false, resolvePoly?_fresh_7_succ oracle env true 2 false false]
  | 10 =>
    unfold MiniRust.Poly.resolvePoly?
    have hget : getPolyTy? b 10 = Except.ok (.Ref .Mutable 9) := rfl
    rw [hget]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    rw [resolvePoly?_fresh_9_succ oracle env true (m + 2) false false, resolvePoly?_fresh_9_succ oracle env true 2 false false]
  | n + 11 =>
    rw [resolvePoly?_fresh_ge11 oracle env allowPo n (m + 4) nst nnt,
      resolvePoly?_fresh_ge11 oracle env allowPo n 4 nst nnt]

private theorem swapShowcase_bundleFuelStable_fresh (oracle : LayoutOracle) :
    BundleFuelStable X86_64 { swapShowcaseBundle with oracle }.withFreshClosures := by
  intro env id allowPo fuel nst nnt r hge hres
  obtain ⟨m, rfl⟩ : ∃ m, fuel = m + 5 := ⟨fuel - 5, by omega⟩
  rw [show m + 5 + 1 = (m + 1) + 5 from by omega,
    resolvePoly?_step_fresh_oracle oracle env allowPo id (m + 1) nst nnt,
    ← resolvePoly?_step_fresh_oracle oracle env allowPo id m nst nnt]
  exact hres

theorem swapShowcase_universal_oracle_safe_io
    (oracle : LayoutOracle) (prog : Program)
    (hmono : monomorphizeWithOracle? X86_64 swapShowcaseBundle oracle = .ok prog)
    (hInit : prog.InitOk X86_64 = true)
    (horacle : OracleValid X86_64 (traitsStubProgram swapShowcaseBundle) { swapShowcaseBundle with oracle })
    (hexact : ∀ declId, OracleDeclExactNonLegacy X86_64 prog { swapShowcaseBundle with oracle }.withFreshClosures declId)
    (hOracle : OracleNoCycleStubs { swapShowcaseBundle with oracle })
    (hfn_lt : prog.functions.entries.length < UInt32.size)
    (hvt_lt : prog.vtables.entries.length < UInt32.size)
    (hglob_lt : 1 + swapShowcaseBundle.globals.foldl (fun m g => max m g.id) 0 +
      prog.globals.entries.length < UInt32.size) :
    SafeStepsIO (fun s => (Machine.step s).run)
      (fun info _ _ => Machine.TermOkModLeakAndDeadlock info) "" ""
      (Machine.new (BasicMem X86_64) prog () .Stdout .Stderr).run := by
  refine llbc_poly_verify_io_universal_oracle_closed (T := X86_64)
    swapShowcaseBundle swapShowcaseBundle_idsWf oracle prog hmono hInit horacle
    (swapShowcase_bundlePolyTysWf_fresh oracle prog) hexact hOracle hfn_lt hvt_lt hglob_lt
    swapShowcase_widePtrWf
    (fun {_ _ _ _} => TermOkModLeakAndDeadlockPost (GF := LLBCGF))
    (fun info _ _ => Machine.TermOkModLeakAndDeadlock info)
    (fun info _ _ => by
      unfold TermOkModLeakAndDeadlockPost
      iintro ⟨_, %h⟩; imodintro; ipureintro; exact h)
    ?_
  intro _ _ _ _ _ γt pc tbl mainId mainName pf mainFn
    hpc_bundle hpc_prog _hpc_stdout _hpc_stderr hspec hpf hmain_get hinst
  have hFuel : BundleFuelStable X86_64 pc.bundle :=
    hpc_bundle ▸ swapShowcase_bundleFuelStable_fresh oracle
  have hmain_id : mainId = mainFunId := by
    have hs := hspec.hstart
    dsimp [swapShowcaseBundle] at hs
    exact Option.some.inj hs.symm
  subst hmain_id
  have hpf_eq : pf = mainPolyFun := by
    have hf : findFun? { swapShowcaseBundle with oracle }.withFreshClosures mainFunId = .ok mainPolyFun := rfl
    rw [hf] at hpf; exact (Except.ok.inj hpf).symm
  subst hpf_eq
  have hstd_main : StandardFunInst X86_64 pc.bundle pc.env.prog tbl mainPolyFun
      { tyArgs := [], constArgs := [], traitArgs := [] } mainFn := by
    have h1 : FunInstFull X86_64 pc.bundle pc.env.prog tbl mainPolyFun
        { tyArgs := [], constArgs := [], traitArgs := [] } mainFn := by
      rw [hpc_bundle, hpc_prog]; exact hinst
    exact h1.asStandard rfl rfl rfl rfl
  have hinst_swap : ∀ (κ : InstCtx X86_64 LLBCGF pc (SemCtx.empty (GF := LLBCGF)))
      (fnName : FnName) (func : Function),
      EnvDynKeysNorm κ.monoEnv →
      tbl.fnOfKey { funId := swapFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl swapPolyFun κ.monoEnv func := by
    intro κ fnName func hNorm hkey hfn
    have hfn' : prog.functions.get fnName = some func := by simpa [hpc_prog] using hfn
    have hf : findFun? { swapShowcaseBundle with oracle }.withFreshClosures swapFunId = .ok swapPolyFun := rfl
    obtain ⟨pf', fn', hpf', hget', hi'⟩ := hspec.lookup_standardFunInst rfl rfl rfl
      κ.monoEnv_noCycleStubs.1 hNorm hkey
      (fun pf'' h => by rw [hf] at h; rw [← Except.ok.inj h]; rfl)
      (fun pf'' h => by rw [hf] at h; rw [← Except.ok.inj h]; rfl)
      (fun pf'' h => by rw [hf] at h; rw [← Except.ok.inj h]; rfl)
      (fun pf'' h => by rw [hf] at h; rw [← Except.ok.inj h]; rfl)
    rw [hf] at hpf'
    have hpf_sw : pf' = swapPolyFun := (Except.ok.inj hpf').symm
    subst hpf_sw
    rw [hfn'] at hget'
    have hfn_eq : fn' = func := (Option.some.inj hget').symm
    subst hfn_eq
    rw [hpc_bundle, hpc_prog]; exact hi'
  have hinst_opt : ∀ (κ : InstCtx X86_64 LLBCGF pc (SemCtx.empty (GF := LLBCGF)))
      (fnName : FnName) (func : Function),
      EnvDynKeysNorm κ.monoEnv →
      tbl.fnOfKey { funId := matchOptFunId, env := κ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some func →
      StandardFunInst X86_64 pc.bundle pc.env.prog tbl matchOptPolyFun κ.monoEnv func := by
    intro κ fnName func hNorm hkey hfn
    have hfn' : prog.functions.get fnName = some func := by simpa [hpc_prog] using hfn
    have hf : findFun? { swapShowcaseBundle with oracle }.withFreshClosures matchOptFunId = .ok matchOptPolyFun := rfl
    obtain ⟨pf', fn', hpf', hget', hi'⟩ := hspec.lookup_standardFunInst rfl rfl rfl
      κ.monoEnv_noCycleStubs.1 hNorm hkey
      (fun pf'' h => by rw [hf] at h; rw [← Except.ok.inj h]; rfl)
      (fun pf'' h => by rw [hf] at h; rw [← Except.ok.inj h]; rfl)
      (fun pf'' h => by rw [hf] at h; rw [← Except.ok.inj h]; rfl)
      (fun pf'' h => by rw [hf] at h; rw [← Except.ok.inj h]; rfl)
    rw [hf] at hpf'
    have hpf_opt : pf' = matchOptPolyFun := (Except.ok.inj hpf').symm
    subst hpf_opt
    rw [hfn'] at hget'
    have hfn_eq : fn' = func := (Option.some.inj hget').symm
    subst hfn_eq
    rw [hpc_bundle, hpc_prog]; exact hi'
  have hpc_poly : pc.bundle.polyTypes = swapShowcaseBundle.polyTypes := by rw [hpc_bundle]; rfl
  have hpc_adts : pc.bundle.adts = swapShowcaseBundle.adts := by rw [hpc_bundle]; rfl
  have hmain_abi : MainFnAbiOk mainFn := by
    let κ0 : InstCtx X86_64 LLBCGF pc (SemCtx.empty (GF := LLBCGF)) := InstCtx.empty
    obtain ⟨r_unit, hres_unit, hunit_ty, _⟩ := swap_resolvePoly?_unitId (pc := pc) hpc_poly κ0
    obtain ⟨r_0, hres_0, hmfn_0⟩ := hstd_main.locals_ok 0 unitId (by simp [mainPolyFun])
    have hr0_eq : r_0 = r_unit := by
      have h0 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_0 := hres_0
      have h1 : MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ0.monoEnv unitId false 64 = .ok r_unit := hres_unit
      rw [h1] at h0; exact (Except.ok.inj h0).symm
    rw [hr0_eq, hunit_ty] at hmfn_0
    exact MainFnAbiOk.of_unit (by simpa [mainPolyFun] using hstd_main.cc_eq)
      (by simpa [mainPolyFun] using hstd_main.args_eq)
      (by simpa [mainPolyFun, hstd_main.ret_eq] using hmfn_0)
  refine ⟨mainSpec (GF := LLBCGF), ?_⟩
  iintro Hpool _ _ %hfn_ptrs_prog _ _ _ _ _ _
  have hfn_ptrs : ∀ {fnName func}, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr := by
    intro fnName func hfn
    exact hfn_ptrs_prog fnName func (hpc_prog ▸ hfn)
  imodintro
  isplitr; · ipureintro; exact hmain_abi
  isplitl [Hpool]; · iexact Hpool
  isplitr
  · exact main_spec_verified (pc := pc) (tbl := tbl) hpc_poly hpc_adts swapShowcase_widePtrWf
      hFuel (hpc_prog ▸ hInit) (TermOkModLeakAndDeadlockPost (GF := LLBCGF)) mainFn
      hstd_main hinst_swap hinst_opt hfn_ptrs
  isplitr
  · unfold mainSpec; ipureintro; rfl
  · iintro %_ _; imodintro; isplit <;>
    · unfold TermOkModLeakAndDeadlockPost TermOkModLeakAndDeadlockPred
      ipureintro; trivial

private theorem resolvePoly?_int3_eq
    (bundle1 bundle2 : PolyBundle) (env1 env2 : MonoEnv) (allowPo : Bool) (fuel' : Nat)
    (nst nnt : Bool := true)
    (hgp1 : getPolyTy? bundle1 3 = .ok (.Int scU32Int))
    (hgp2 : getPolyTy? bundle2 3 = .ok (.Int scU32Int)) :
    MiniRust.Poly.resolvePoly? X86_64 bundle1 env1 3 allowPo (fuel' + 1) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 bundle2 env2 3 allowPo (fuel' + 1) nst nnt := by
  unfold MiniRust.Poly.resolvePoly?
  rw [hgp1, hgp2]
  rfl

private theorem resolvePoly?_tv0_eq_of_tyArgs_eq
    (bundle : PolyBundle) (env1 env2 : MonoEnv) (allowPo : Bool) (fuel' : Nat)
    (nst nnt : Bool := true)
    (hgp : getPolyTy? bundle 0 = .ok (.TypeVar 0 0))
    (hty : env1.tyArgs = env2.tyArgs) :
    MiniRust.Poly.resolvePoly? X86_64 bundle env1 0 allowPo (fuel' + 1) nst nnt =
      MiniRust.Poly.resolvePoly? X86_64 bundle env2 0 allowPo (fuel' + 1) nst nnt := by
  unfold MiniRust.Poly.resolvePoly?
  rw [hgp]
  dsimp only [bind, Except.bind]
  rw [hty]

private theorem resolvePoly?_tv0_step
    (bundle : PolyBundle) (env : MonoEnv) (allowPo : Bool) (fuel' : Nat)
    (nst nnt : Bool := true)
    (hgp : getPolyTy? bundle 0 = .ok (.TypeVar 0 0)) :
    MiniRust.Poly.resolvePoly? X86_64 bundle env 0 allowPo (fuel' + 1) nst nnt =
      match env.tyArgs[0]? with
      | some r =>
        if (r.isPointeeOnly && !allowPo) = true then
          do
            (throw "type variable 0 bound to pointee-only placeholder cannot be used by value" : Except String Unit)
            Pure.pure { r with
              nicheTree := if nnt then r.nicheTree else .none
              poTree := if nst then r.poTree else .plain }
        else
          Pure.pure { r with
            nicheTree := if nnt then r.nicheTree else .none
            poTree := if nst then r.poTree else .plain }
      | none => throw "missing TypeVar 0 in env" := by
  unfold MiniRust.Poly.resolvePoly?
  rw [hgp]
  rfl

/-- Concrete non-vacuity helper for `OracleDeclExactNonLegacy` on `{ swapShowcaseBundle with oracle }.withFreshClosures`:
    for `Pair` (0) and `MyOption` (1), ANY `LayoutOracle` whose entries have consistent
    `typeArgPointees`/`typeArgPointeeOnly` lengths and empty trait arguments satisfies
    `∀ declId, OracleDeclExactNonLegacy ...`. -/
theorem swapShowcase_oracleExact_of_entries (oracle : LayoutOracle) (prog : Program)
    (hentries : ∀ entry ∈ oracle.entries,
      entry.declId = pairDeclId ∨ entry.declId = optDeclId →
      entry.typeArgPointees.length = entry.typeArgs.length ∧
      entry.typeArgPointeeOnly.length = entry.typeArgs.length ∧
      (entry.typeArgDynAssocValKeys = [] ∨ entry.typeArgDynAssocValKeys.length = entry.typeArgs.length) ∧
      entry.resolvedTraitArgs = [] ∧
      entry.traitRefs = [] ∧
      entry.typeArgDynAssocs.all List.isEmpty = true ∧
      entry.typeArgDynAssocArgKeys.all (fun ys => ys.all Option.isNone) = true) :
    ∀ declId, OracleDeclExactNonLegacy X86_64 prog { swapShowcaseBundle with oracle }.withFreshClosures declId := by
  have hgp3a : getPolyTy? ({ swapShowcaseBundle with oracle }.withFreshClosures.withFreshClosures) 3 = .ok (.Int scU32Int) := rfl
  have hgp3b : getPolyTy? ({ swapShowcaseBundle with oracle }.withFreshClosures) 3 = .ok (.Int scU32Int) := rfl
  have hgp0a : getPolyTy? ({ swapShowcaseBundle with oracle }.withFreshClosures.withFreshClosures) 0 = .ok (.TypeVar 0 0) := rfl
  have hgp0b : getPolyTy? ({ swapShowcaseBundle with oracle }.withFreshClosures) 0 = .ok (.TypeVar 0 0) := rfl
  intro declId
  rcases declId with _ | _ | d
  · intro adt hadt
    have h0 : findAdt? ({ swapShowcaseBundle with oracle }.withFreshClosures) 0 = .ok pairAdtDecl := rfl
    rw [h0] at hadt; cases hadt
    refine ⟨?_, ?_⟩
    · intro tArgs cArgs trArgs hmem
      have hmem' : PolyTyDef.Adt 0 tArgs cArgs trArgs ∈ [
          .TypeVar 0 0, .Ref .Mutable 0, .FnDef, .Int scU32Int, .Ref .Mutable 2,
          .Adt pairDeclId [] [] [], .Ref .Mutable 5, .Adt optDeclId [0] [] [],
          .Ref .Mutable 7, .Adt optDeclId [3] [] [], .Ref .Mutable 9] := hmem
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem'
      rcases hmem' with h | h | h | h | h | h | h | h | h | h | h <;> cases h; rfl
    · intro entry hmem hdecl
      obtain ⟨h1, h2, _, h3, h4, hdaAllEmpty, _⟩ := hentries entry hmem (Or.inl hdecl)
      refine ⟨h1, h2, by rw [h3]; rfl, ⟨by simp [h4], ?_⟩, ?_, ?_, ?_⟩
      · intro eEnv _ fid hfid
        simp only [pairAdtDecl, u32Id, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfid
        rcases hfid with rfl | rfl <;>
          exact resolvePoly?_int3_eq _ _ _ _ false 63 true true hgp3a hgp3a
      · intro tr htr; rw [h3] at htr; cases htr
      · intro da hda
        simp only [List.all_eq_true, List.isEmpty_iff] at hdaAllEmpty
        rw [hdaAllEmpty da hda]; trivial
      · intro rTys mConsts rTraits _ _ _ rTys' entryEnv adtEnv fid r₁ r₂ hfid hr₁ hr₂
        simp only [pairAdtDecl, u32Id, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfid
        rcases hfid with rfl | rfl <;> {
          have heq := resolvePoly?_int3_eq _ _ entryEnv adtEnv false 63 true true hgp3a hgp3b
          rw [heq, hr₂] at hr₁
          cases hr₁
          exact ⟨rfl, rfl⟩
        }
  · intro adt hadt
    have h0 : findAdt? ({ swapShowcaseBundle with oracle }.withFreshClosures) 1 = .ok optAdtDecl := rfl
    rw [h0] at hadt; cases hadt
    refine ⟨?_, ?_⟩
    · intro tArgs cArgs trArgs hmem
      have hmem' : PolyTyDef.Adt 1 tArgs cArgs trArgs ∈ [
          .TypeVar 0 0, .Ref .Mutable 0, .FnDef, .Int scU32Int, .Ref .Mutable 2,
          .Adt pairDeclId [] [] [], .Ref .Mutable 5, .Adt optDeclId [0] [] [],
          .Ref .Mutable 7, .Adt optDeclId [3] [] [], .Ref .Mutable 9] := hmem
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem'
      rcases hmem' with h | h | h | h | h | h | h | h | h | h | h <;> cases h <;> rfl
    · intro entry hmem hdecl
      obtain ⟨h1, h2, _, h3, h4, hdaAllEmpty, _⟩ := hentries entry hmem (Or.inr hdecl)
      refine ⟨h1, h2, by rw [h3]; rfl, ⟨by simp [h4], ?_⟩, ?_, ?_, ?_⟩
      · intro eEnv _ fid hfid
        rcases hfid with ⟨vn, vd, fs, hvs, hfs⟩
        simp only [tv0Id, List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hvs
        rcases hvs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · cases hfs
        · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hfs
          subst hfs
          exact resolvePoly?_tv0_eq_of_tyArgs_eq _ _ _ false 63 true true hgp0a rfl
      · intro tr htr; rw [h3] at htr; cases htr
      · intro da hda
        simp only [List.all_eq_true, List.isEmpty_iff] at hdaAllEmpty
        rw [hdaAllEmpty da hda]; trivial
      · intro rTys mConsts rTraits _ _ _ rTys' entryEnv adtEnv fid r₁ r₂ hfid hr₁ hr₂
        rcases hfid with ⟨vn, vd, fs, hvs, hfs⟩
        simp only [tv0Id, List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hvs
        rcases hvs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · cases hfs
        · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hfs
          subst hfs
          rw [resolvePoly?_tv0_step _ _ false 63 true true hgp0a] at hr₁
          rw [resolvePoly?_tv0_step _ _ false 63 true true hgp0b] at hr₂
          cases rTys with
          | nil =>
            simp [adtEnv, throw, throwThe, MonadExceptOf.throw] at hr₂
          | cons r0 rs =>
            cases hpo : r0.isPointeeOnly with
            | true =>
              simp [adtEnv, hpo, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hr₂
            | false =>
              simp [entryEnv, adtEnv, rTys', List.zipIdx_cons, hpo, Pure.pure, Except.pure] at hr₁ hr₂
              rw [← hr₁, ← hr₂]
              exact ⟨rfl, rfl⟩
  · refine OracleDeclExactNonLegacy.of_no_adt (fun adt hadt => ?_)
    simp [findAdt?, PolyBundle.withFreshClosures, swapShowcaseBundle, pairDeclId, optDeclId] at hadt

private def scU8Int : IntType := { signed := .Unsigned, size := Size.fromBytesConst 1 }
private def scAlign4 : Align := (Align.fromBytesConst 4).get (by decide)
private def scU32Pointee : PointeeInfo :=
  { layout := .Sized scU32Int.size scAlign4, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }

/-- Concrete `OracleEntry` for `MyOption<u32>` (`8` bytes, align `4`, `u8` tag at offset `0`, payload `u32` at offset `4`). -/
def concreteOptU32Entry : OracleEntry where
  declId := optDeclId
  name := "MyOption"
  typeArgs := [scU32Ty]
  typeArgPointees := [scU32Pointee]
  typeArgPointeeOnly := [false]
  typeArgNominalKeys := [.int scU32Int]
  constArgs := []
  traitRefs := []
  resolvedTraitArgs := []
  monoTy := .Enum
    ⟨[(0, { ty := .Tuple [] ⟨Size.fromBytesConst 8, scAlign4, none⟩ none, tagger := ⟨[(Size.ZERO, (scU8Int, 0))]⟩ }),
      (1, { ty := .Tuple [(Size.fromBytesConst 4, scU32Ty)] ⟨Size.fromBytesConst 8, scAlign4, none⟩ none, tagger := ⟨[(Size.ZERO, (scU8Int, 1))]⟩ })]⟩
    scU8Int
    (.Branch Size.ZERO scU8Int .Invalid ⟨[((0, 1), .Known 0), ((1, 2), .Known 1)]⟩)
    (Size.fromBytesConst 8) scAlign4
  pointeeInfo := some
    { layout := .Sized (Size.fromBytesConst 8) scAlign4, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
  markerTraitsExact := true
  pointeeOnly := false

/-- Concrete **NON-EMPTY** `LayoutOracle` #1 (standard sequential layout for `Pair`: offsets `0, 4`, size `8`). -/
def swapShowcaseConcreteOracle : LayoutOracle where
  entries := [
    { declId := pairDeclId
      name := "Pair"
      typeArgs := []
      typeArgPointees := []
      typeArgPointeeOnly := []
      constArgs := []
      traitRefs := []
      resolvedTraitArgs := []
      monoTy := .Tuple [(Size.ZERO, scU32Ty), (Size.fromBytesConst 4, scU32Ty)] ⟨Size.fromBytesConst 8, scAlign4, none⟩ none
      pointeeInfo := some
        { layout := .Sized (Size.fromBytesConst 8) scAlign4, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
      markerTraitsExact := true
      pointeeOnly := false },
    concreteOptU32Entry
  ]

/-- Concrete **NON-EMPTY** `LayoutOracle` #2 (reordered + padded `#[repr(Rust)]` layout for `Pair`:
    field 0 at offset `8`, field 1 at offset `0`, total size `16`). -/
def swapShowcasePaddedOracle : LayoutOracle where
  entries := [
    { declId := pairDeclId
      name := "Pair"
      typeArgs := []
      typeArgPointees := []
      typeArgPointeeOnly := []
      constArgs := []
      traitRefs := []
      resolvedTraitArgs := []
      monoTy := .Tuple [(Size.fromBytesConst 8, scU32Ty), (Size.ZERO, scU32Ty)] ⟨Size.fromBytesConst 16, scAlign4, none⟩ none
      pointeeInfo := some
        { layout := .Sized (Size.fromBytesConst 16) scAlign4, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
      markerTraitsExact := true
      pointeeOnly := false },
    concreteOptU32Entry
  ]

theorem swapShowcaseConcreteOracle_nonempty : swapShowcaseConcreteOracle.entries.length = 2 := rfl
theorem swapShowcasePaddedOracle_nonempty : swapShowcasePaddedOracle.entries.length = 2 := rfl

/-- Machine-checked non-vacuity of `OracleDeclExactNonLegacy` on the non-empty `swapShowcaseConcreteOracle`. -/
theorem swapShowcaseConcreteOracle_exact (prog : Program) :
    ∀ declId, OracleDeclExactNonLegacy X86_64 prog
      { swapShowcaseBundle with oracle := swapShowcaseConcreteOracle }.withFreshClosures declId :=
  swapShowcase_oracleExact_of_entries swapShowcaseConcreteOracle prog (fun entry hmem _ => by
    change entry ∈ swapShowcaseConcreteOracle.entries at hmem
    simp only [swapShowcaseConcreteOracle, concreteOptU32Entry, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
    rcases hmem with rfl | rfl <;> exact ⟨rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl⟩)

/-- Machine-checked non-vacuity of `OracleDeclExactNonLegacy` on the reordered/padded non-empty `swapShowcasePaddedOracle`. -/
theorem swapShowcasePaddedOracle_exact (prog : Program) :
    ∀ declId, OracleDeclExactNonLegacy X86_64 prog
      { swapShowcaseBundle with oracle := swapShowcasePaddedOracle }.withFreshClosures declId :=
  swapShowcase_oracleExact_of_entries swapShowcasePaddedOracle prog (fun entry hmem _ => by
    change entry ∈ swapShowcasePaddedOracle.entries at hmem
    simp only [swapShowcasePaddedOracle, concreteOptU32Entry, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
    rcases hmem with rfl | rfl <;> exact ⟨rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl⟩)

/-- `OracleNoCycleStubs` for the concrete non-empty `swapShowcaseConcreteOracle`. -/
theorem swapShowcaseConcreteOracle_noCycleStubs :
    OracleNoCycleStubs { swapShowcaseBundle with oracle := swapShowcaseConcreteOracle } := by
  intro e he
  simp only [swapShowcaseConcreteOracle, concreteOptU32Entry, List.mem_cons, List.not_mem_nil, _root_.or_false] at he
  rcases he with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- `OracleNoCycleStubs` for the padded non-empty `swapShowcasePaddedOracle`. -/
theorem swapShowcasePaddedOracle_noCycleStubs :
    OracleNoCycleStubs { swapShowcaseBundle with oracle := swapShowcasePaddedOracle } := by
  intro e he
  simp only [swapShowcasePaddedOracle, concreteOptU32Entry, List.mem_cons, List.not_mem_nil, _root_.or_false] at he
  rcases he with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- `OracleValid` for the standard non-empty `swapShowcaseConcreteOracle`,
    discharged directly in the Lean kernel via `checkBundleOracle_sound` (`by cbv`). -/
theorem swapShowcaseConcreteOracle_valid :
    OracleValid X86_64 (traitsStubProgram swapShowcaseBundle)
      { swapShowcaseBundle with oracle := swapShowcaseConcreteOracle } :=
  checkBundleOracle_sound X86_64 (traitsStubProgram swapShowcaseBundle)
    { swapShowcaseBundle with oracle := swapShowcaseConcreteOracle } (by cbv)

/-- `OracleValid` for the reordered + padded non-empty `swapShowcasePaddedOracle`,
    discharged directly in the Lean kernel via `checkBundleOracle_sound` (`by cbv`). -/
theorem swapShowcasePaddedOracle_valid :
    OracleValid X86_64 (traitsStubProgram swapShowcaseBundle)
      { swapShowcaseBundle with oracle := swapShowcasePaddedOracle } :=
  checkBundleOracle_sound X86_64 (traitsStubProgram swapShowcaseBundle)
    { swapShowcaseBundle with oracle := swapShowcasePaddedOracle } (by cbv)

end UniversalOracleAdequacyAndWitnesses

end LLBC.Showcases.PolySwapAndEnum
