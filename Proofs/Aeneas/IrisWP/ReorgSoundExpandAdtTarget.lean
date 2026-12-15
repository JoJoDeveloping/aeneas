/-
  Phase-2 Wave-3B Target-Replacement & State-Body Transport for ADT / Tuple / Box Expansions
  (`Aeneas.IrisWP.ReorgSoundExpandAdtTarget`, Milestone `M49a`).

  Imports `ReorgSoundExpandAdtTargetCore` (≤ 3,450 LoC, clean):
  1. `NestedInnerAddrPins`, `OwnValShrOnly`, `evalSymVal_replaceInCtx_pres`, & Mode-A 3-branch
     `AnonMutPayloads` transport across `replaceWithVal?` (including `.anonHole` through `.borrowMut`)
  2. `symBInnerCoherent_replaceWithVal_pres`
  3. `ExpandSymAdtProp` (for both `.symHole` and `.absHole`), `ReorgExpandAdtReady` (using `shrReqsNil`),
     `ExpandSymBAdtProp`, & body-peek helpers (paired with `ReorgSoundExpandAdtTargetSymB`)
-/
import Proofs.Aeneas.IrisWP.ReorgSoundExpandAdtTargetCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl TraitRef VariantDecl FieldDecl)
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section ReorgSoundExpandAdtTargetSec

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-! ## Section 1: `NestedInnerAddrPins`, `OwnValShrOnly`, & Mode-A `AnonMutPayloads` Target Transport -/

/-- Inverse of `BorShrFracMap.atInner` (`p = 0 :: rest`). -/
def BorShrFracMap.ofInner (F : BorShrFracMap) : BorShrFracMap where
  get? p ℓ := match p with | 0 :: rest => F.get? rest ℓ | _ => none

@[simp] theorem BorShrFracMap.ofInner_atInner (F : BorShrFracMap) :
    F.ofInner.atInner = F := by
  cases F; rfl

/-- Construct a `BorShrFracMap` from field-indexed maps `fs` (`(ofFields fs).atIdx i = fs[i]`). -/
def BorShrFracMap.ofFields (fs : List BorShrFracMap) : BorShrFracMap where
  get? p ℓ := match p with
    | i :: rest => match fs[i]? with | some Fᵢ => Fᵢ.get? rest ℓ | none => none
    | [] => none

theorem BorShrFracMap.ofFields_atIdx (fs : List BorShrFracMap) {i : Nat} {Fᵢ : BorShrFracMap}
    (h : fs[i]? = some Fᵢ) : (BorShrFracMap.ofFields fs).atIdx i = Fᵢ := by
  cases Fᵢ; simp [BorShrFracMap.ofFields, BorShrFracMap.atIdx, h]

/-- Clone `vals` at `σ_new ↦ vals σ_old` (`SymValEnv.copyKey`). -/
def SymValEnv.copyKey {ctx : PolyTyCtx Eff krate fd}
    (vals : SymValEnv ctx) (σ_new σ_old : SymId) : SymValEnv ctx :=
  { vals with sym := fun s τ => if s == σ_new then vals σ_old τ else vals s τ }

theorem SymValEnv.copyKey_self {ctx : PolyTyCtx Eff krate fd}
    (vals : SymValEnv ctx) (σ_new σ_old : SymId) (τ : SymTy) :
    (vals.copyKey σ_new σ_old) σ_new τ = vals σ_old τ := by
  simp

theorem SymValEnv.copyKey_ne {ctx : PolyTyCtx Eff krate fd}
    (vals : SymValEnv ctx) (σ_new σ_old : SymId) {s : SymId} (hne : s ≠ σ_new) (τ : SymTy) :
    (vals.copyKey σ_new σ_old) s τ = vals s τ := by
  simp [beq_false_of_ne hne]

private theorem tgt_hasNoSymB_imp_containsSymB_false {v : SymVal} (h : v.hasNoSymB = true) (s : SymId) :
    v.containsSymB s = false := by
  induction v using SymVal.ind with
  | symB _ _ => simp [SymVal.hasNoSymB] at h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [SymVal.containsSymB] using ih (by simpa [SymVal.hasNoSymB] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
    rw [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _
    have hfb : f.hasNoSymB = true := by
      cases hc : f.hasNoSymB with
      | true => rfl
      | false => have := h ⟨f, hf⟩ (List.mem_attach _ _); simp [hc] at this
    simpa using ih f hf hfb
  | _ => simp [SymVal.containsSymB]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tgt_containsSymTy_containsSym {σ : SymId} {τ₀ : SymTy} {v : SymVal}
    (h : symValContainsSymTy σ τ₀ v) : v.containsSym σ = true := by
  induction h with
  | sym => simp [SymVal.containsSym]
  | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
  | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hf, ih⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tgt_evalSymValTuple_len_eq {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals : SymValEnv ctx} :
    ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω vals vs τs tup → vs.length = τs.length
  | [], [], _, .nil => rfl
  | [_], [_], _, .single _ => rfl
  | _ :: _ :: _, _ :: _ :: _, _, .cons _ h => by
    simpa using tgt_evalSymValTuple_len_eq h

private theorem tgt2_extTreeMap_erase_cons_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v : β} (hm : m[k]? = some v) :
    m.toList.Perm ((k, v) :: (m.erase k).toList) := by
  have hnd1 := cntExtTreeMap_toList_nodup m
  have hnd_er := cntExtTreeMap_toList_nodup (m.erase k)
  have hnotin : (k, v) ∉ (m.erase k).toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]; simp
  have hnd2 : ((k, v) :: (m.erase k).toList).Nodup := List.nodup_cons.mpr ⟨hnotin, hnd_er⟩
  apply cntPerm_of_nodup_iff hnd1 hnd2; intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_cons,
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro hk'; by_cases heq : k' = k
    · subst heq; rw [hm] at hk'; cases hk'; exact Or.inl rfl
    · exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm heq, hk'])
  · rintro (heq | hmem)
    · cases heq; exact hm
    · by_cases hcmp : cmp k k' = .eq
      · simp [hcmp] at hmem
      · simp [hcmp] at hmem; exact hmem

private theorem tgt2_extTreeMap_insert_some_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v_old : β} (v_new : β) (_hsome : m[k]? = some v_old) :
    (m.insert k v_new).toList.Perm ((k, v_new) :: (m.erase k).toList) := by
  have hnd1 := cntExtTreeMap_toList_nodup (m.insert k v_new)
  have hnd2 : ((k, v_new) :: (m.erase k).toList).Nodup := List.nodup_cons.mpr ⟨by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]; simp, cntExtTreeMap_toList_nodup (m.erase k)⟩
  apply cntPerm_of_nodup_iff hnd1 hnd2; intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
    List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro hk'; by_cases heq : k = k'
    · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq] at hk'; exact Or.inl (Prod.ext rfl hk'.symm)
    · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp only [hc, ↓reduceIte] at hk'; exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, heq, hk'])
  · rintro (heq | hmem)
    · cases heq; simp [Std.ReflCmp.compare_self]
    · by_cases heq : k = k'
      · subst heq; simp at hmem
      · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
        simp only [hc, ↓reduceIte]; simp only [Std.LawfulEqCmp.compare_eq_iff_eq, heq, ↓reduceIte] at hmem; exact hmem

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem tgt_containsBorrowMut_false_children {v : SymVal}
    (hnbm : ∀ ℓ, v.containsBorrowMut ℓ = false) :
    (match v with
     | .box inner | .loanShr _ inner => ∀ ℓ, inner.containsBorrowMut ℓ = false
     | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs => ∀ f ∈ fs, ∀ ℓ, f.containsBorrowMut ℓ = false
     | .borrowMut _ _ => False
     | _ => True) := by
  cases v with
  | borrowMut ℓ₀ _ => have h0 := hnbm ℓ₀; simp [SymVal.containsBorrowMut] at h0
  | box inner | loanShr _ inner => intro ℓ; simpa [SymVal.containsBorrowMut] using hnbm ℓ
  | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
    intro f hf ℓ; have h0 := hnbm ℓ; rw [SymVal.containsBorrowMut, List.any_eq_false] at h0
    exact Bool.eq_false_iff.mpr fun ht => h0 ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
  | _ => trivial

/-- Any `v` with `∀ ℓ, v.containsBorrowMut ℓ = false` leaves `NestedInnerAddrPinsStep` unchanged
    and produces `iprop(emp)` (`AnonMutPayloads` hole invariant). -/
theorem nestedInnerAddrPinsStep_of_noBorrowMut {krate : Crate} {L io : LLBC.Loan → LLBC.Loan}
    {placePin : BackSlotKey → List MrPlace} {ℓ_outer : LLBC.Loan} :
    ∀ (v : SymVal), (∀ ℓ, v.containsBorrowMut ℓ = false) →
      ∀ (nextIdx : RegionVar → Nat) (τ : SymTy),
        (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx v τ).2 = nextIdx ∧
        ((NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx v τ).1 ⊣⊢@{IProp GF} iprop(emp)) := by
  have hlist : ∀ (fs : List SymVal),
      (∀ f ∈ fs, ∀ nextIdx τ,
        (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx f τ).2 = nextIdx ∧
        ((NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx f τ).1 ⊣⊢@{IProp GF} iprop(emp))) →
      ∀ (nextIdx : RegionVar → Nat) (τs : List SymTy),
        (NestedInnerAddrPinsList (GF := GF) krate L io placePin ℓ_outer nextIdx fs τs).2 = nextIdx ∧
        ((NestedInnerAddrPinsList (GF := GF) krate L io placePin ℓ_outer nextIdx fs τs).1 ⊣⊢@{IProp GF} iprop(emp)) := by
    intro fs hih; induction fs with
    | nil => intro nextIdx τs; cases τs <;> rw [NestedInnerAddrPinsList.eq_def] <;> exact ⟨rfl, .rfl⟩
    | cons f fs ih =>
      intro nextIdx τs; cases τs with
      | nil => rw [NestedInnerAddrPinsList.eq_def]; exact ⟨rfl, .rfl⟩
      | cons τ τs =>
        rw [NestedInnerAddrPinsList.eq_def]; dsimp only
        have h1 := hih f (.head _) nextIdx τ
        have h2 := ih (fun g hg => hih g (.tail _ hg)) (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx f τ).2 τs
        rw [h1.1] at h2 ⊢
        refine ⟨h2.1, (BI.sep_congr h1.2 h2.2).trans BI.emp_sep⟩
  intro v hnbm nextIdx τ
  induction v using SymVal.ind generalizing nextIdx τ with
  | borrowMut ℓ₀ _ => exact False.elim (tgt_containsBorrowMut_false_children hnbm)
  | box inner ih =>
    have hnbm' : ∀ ℓ, inner.containsBorrowMut ℓ = false := tgt_containsBorrowMut_false_children hnbm
    suffices hs : ∀ τ₀ : SymTy,
        (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx (.box inner) τ₀).2 = nextIdx ∧
        ((NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx (.box inner) τ₀).1 ⊣⊢@{IProp GF} iprop(emp)) from hs τ
    intro τ₀; induction τ₀ with
    | pattern b _ ihb => rw [NestedInnerAddrPinsStep.eq_def]; exact ihb
    | box i => rw [NestedInnerAddrPinsStep.eq_def]; exact ih hnbm' nextIdx i
    | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def] <;> exact ⟨rfl, .rfl⟩
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; exact ⟨rfl, .rfl⟩
  | tuple fs ih =>
      have hf := tgt_containsBorrowMut_false_children hnbm
      suffices hs : ∀ τ₀ : SymTy,
          (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx (.tuple fs) τ₀).2 = nextIdx ∧
          ((NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx (.tuple fs) τ₀).1 ⊣⊢@{IProp GF} iprop(emp)) from hs τ
      intro τ₀; induction τ₀ with
      | pattern b _ ihb => rw [NestedInnerAddrPinsStep.eq_def]; exact ihb
      | tuple τs =>
        rw [NestedInnerAddrPinsStep.eq_def]; exact hlist fs (fun f hm => ih f hm (hf f hm)) nextIdx τs
      | adt id rs ts cs trs =>
        rw [NestedInnerAddrPinsStep.eq_def]; dsimp only
        cases structFieldSymTys? krate id rs ts cs trs with
        | none => exact ⟨rfl, .rfl⟩
        | some fTys => exact hlist fs (fun f hm => ih f hm (hf f hm)) nextIdx fTys
      | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def] <;> exact ⟨rfl, .rfl⟩
      | _ => rw [NestedInnerAddrPinsStep.eq_def]; exact ⟨rfl, .rfl⟩
  | variant tyId vid disc fs ih =>
    have hf := tgt_containsBorrowMut_false_children hnbm
    suffices hs : ∀ τ₀ : SymTy,
        (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx (.variant tyId vid disc fs) τ₀).2 = nextIdx ∧
        ((NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx (.variant tyId vid disc fs) τ₀).1 ⊣⊢@{IProp GF} iprop(emp)) from hs τ
    intro τ₀; induction τ₀ with
    | pattern b _ ihb => rw [NestedInnerAddrPinsStep.eq_def]; exact ihb
    | adt id rs ts cs trs =>
      rw [NestedInnerAddrPinsStep.eq_def]; dsimp only
      by_cases h : tyId = id
      · subst h; simp only [beq_self_eq_true, ↓reduceIte]
        cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => exact ⟨rfl, .rfl⟩
        | some vTys => exact hlist fs (fun f hm => ih f hm (hf f hm)) nextIdx vTys
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]; exact ⟨by simp, .rfl⟩
    | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def] <;> exact ⟨rfl, .rfl⟩
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; exact ⟨rfl, .rfl⟩
  | array et es ih =>
    have hf := tgt_containsBorrowMut_false_children hnbm
    suffices hs : ∀ τ₀ : SymTy,
        (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx (.array et es) τ₀).2 = nextIdx ∧
        ((NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx (.array et es) τ₀).1 ⊣⊢@{IProp GF} iprop(emp)) from hs τ
    intro τ₀; induction τ₀ with
    | pattern b _ ihb => rw [NestedInnerAddrPinsStep.eq_def]; exact ihb
    | array el _ | slice el =>
      rw [NestedInnerAddrPinsStep.eq_def]; exact hlist es (fun f hm => ih f hm (hf f hm)) nextIdx (es.map fun _ => el)
    | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def] <;> exact ⟨rfl, .rfl⟩
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; exact ⟨rfl, .rfl⟩
  | slice et es ih =>
    have hf := tgt_containsBorrowMut_false_children hnbm
    suffices hs : ∀ τ₀ : SymTy,
        (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx (.slice et es) τ₀).2 = nextIdx ∧
        ((NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx (.slice et es) τ₀).1 ⊣⊢@{IProp GF} iprop(emp)) from hs τ
    intro τ₀; induction τ₀ with
    | pattern b _ ihb => rw [NestedInnerAddrPinsStep.eq_def]; exact ihb
    | array el _ | slice el =>
      rw [NestedInnerAddrPinsStep.eq_def]; exact hlist es (fun f hm => ih f hm (hf f hm)) nextIdx (es.map fun _ => el)
    | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def] <;> exact ⟨rfl, .rfl⟩
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; exact ⟨rfl, .rfl⟩
  | loanShr _ _ _ | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
  | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    suffices hs : ∀ τ₀ : SymTy,
        (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx _ τ₀).2 = nextIdx ∧
        ((NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx _ τ₀).1 ⊣⊢@{IProp GF} iprop(emp)) from hs τ
    intro τ₀; induction τ₀ with
    | pattern _ _ ihb => rw [NestedInnerAddrPinsStep.eq_def]; exact ihb
    | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def] <;> exact ⟨rfl, .rfl⟩
    | adt _ _ _ _ _ => rw [NestedInnerAddrPinsStep.eq_def]; exact ⟨rfl, .rfl⟩
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; exact ⟨rfl, .rfl⟩

/-- `NestedInnerAddrPinsStep` transport across replacing `v_old` with `w` inside `C` when neither
    contains `.borrowMut` (`v_old` and `w` leave `nextIdx` unchanged and yield `emp`). -/
theorem nestedInnerAddrPinsStep_replaceInCtx {krate : Crate} {L io : LLBC.Loan → LLBC.Loan}
    {placePin : BackSlotKey → List MrPlace} {ℓ_outer : LLBC.Loan}
    {v_old w : SymVal} (hno : ∀ ℓ, v_old.containsBorrowMut ℓ = false) (hnw : ∀ ℓ, w.containsBorrowMut ℓ = false) :
    ∀ (C : SymValCtx) (nextIdx : RegionVar → Nat) (τ : SymTy),
      (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx (C.plug w) τ).2 =
        (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx (C.plug v_old) τ).2 ∧
      ((NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx (C.plug v_old) τ).1 ⊣⊢@{IProp GF}
        (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx (C.plug w) τ).1) := by
  have hlist : ∀ (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal) (nextIdx : RegionVar → Nat) (τs : List SymTy),
      (∀ ni t, (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer ni (C_i.plug w) t).2 =
        (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer ni (C_i.plug v_old) t).2 ∧
        ((NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer ni (C_i.plug v_old) t).1 ⊣⊢@{IProp GF}
          (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer ni (C_i.plug w) t).1)) →
      (NestedInnerAddrPinsList (GF := GF) krate L io placePin ℓ_outer nextIdx (pre ++ C_i.plug w :: post) τs).2 =
        (NestedInnerAddrPinsList (GF := GF) krate L io placePin ℓ_outer nextIdx (pre ++ C_i.plug v_old :: post) τs).2 ∧
      ((NestedInnerAddrPinsList (GF := GF) krate L io placePin ℓ_outer nextIdx (pre ++ C_i.plug v_old :: post) τs).1 ⊣⊢@{IProp GF}
        (NestedInnerAddrPinsList (GF := GF) krate L io placePin ℓ_outer nextIdx (pre ++ C_i.plug w :: post) τs).1) := by
    intro pre C_i post nextIdx τs hih; induction pre generalizing nextIdx τs with
    | nil =>
      cases τs with
      | nil => rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; exact ⟨rfl, .rfl⟩
      | cons t ts =>
        rw [List.nil_append, List.nil_append, NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; dsimp only
        obtain ⟨hn, hprop⟩ := hih nextIdx t; rw [hn]
        exact ⟨rfl, BI.sep_congr hprop .rfl⟩
    | cons p ps ih =>
      cases τs with
      | nil => rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; exact ⟨rfl, .rfl⟩
      | cons t ts =>
        rw [List.cons_append, List.cons_append, NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; dsimp only
        obtain ⟨hn, hprop⟩ := ih (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx p t).2 ts
        exact ⟨hn, BI.sep_congr .rfl hprop⟩
  intro C; induction C with
  | hole =>
    intro nextIdx τ
    obtain ⟨hn1, hp1⟩ := nestedInnerAddrPinsStep_of_noBorrowMut (GF := GF) (krate := krate) (L := L) (io := io) (placePin := placePin) (ℓ_outer := ℓ_outer) v_old hno nextIdx τ
    obtain ⟨hn2, hp2⟩ := nestedInnerAddrPinsStep_of_noBorrowMut (GF := GF) (krate := krate) (L := L) (io := io) (placePin := placePin) (ℓ_outer := ℓ_outer) w hnw nextIdx τ
    exact ⟨hn2.trans hn1.symm, hp1.trans hp2.symm⟩
  | box C_i ih =>
    intro nextIdx τ; induction τ generalizing nextIdx with
    | pattern b _ ihb => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact ihb nextIdx
    | box t => simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact ih nextIdx t
    | ref _ _ kd => cases kd <;> (simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only; exact ⟨rfl, .rfl⟩)
    | _ => simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only; exact ⟨rfl, .rfl⟩
  | borrowMut ℓ_i C_i ih =>
    intro nextIdx τ; induction τ generalizing nextIdx with
    | pattern b _ ihb => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact ihb nextIdx
    | ref r t kd => cases kd with
      | Shared => simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact ⟨rfl, .rfl⟩
      | Mut =>
        simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only
        cases hb : t.hasBorrows with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by simp, .rfl⟩
        | true =>
          simp only [↓reduceIte]
          obtain ⟨hn, hp⟩ := ih (fun ρ => if ρ == r then nextIdx ρ + 1 else nextIdx ρ) t
          exact ⟨hn, BI.sep_congr .rfl hp⟩
    | _ => simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only; exact ⟨rfl, .rfl⟩
  | loanShr _ _ _ =>
    intro nextIdx τ; induction τ generalizing nextIdx with
    | pattern b _ ihb => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact ihb nextIdx
    | ref _ _ kd => cases kd <;> simp only [SymValCtx.plug] <;> rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def] <;> dsimp only <;> exact ⟨rfl, .rfl⟩
    | adt _ _ _ _ _ => simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only; exact ⟨rfl, .rfl⟩
    | _ => simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only; exact ⟨rfl, .rfl⟩
  | tuple pre C_i post ih =>
    intro nextIdx τ; induction τ generalizing nextIdx with
    | pattern b _ ihb => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact ihb nextIdx
    | tuple τs => simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact hlist pre C_i post nextIdx τs ih
    | adt id rs ts cs trs =>
      simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only
      cases structFieldSymTys? krate id rs ts cs trs with
      | none => exact ⟨rfl, .rfl⟩ | some fTys => exact hlist pre C_i post nextIdx fTys ih
    | ref _ _ kd => cases kd <;> (simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only; exact ⟨rfl, .rfl⟩)
    | _ => simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only; exact ⟨rfl, .rfl⟩
  | variant tyId vid disc pre C_i post ih =>
    intro nextIdx τ; induction τ generalizing nextIdx with
    | pattern b _ ihb => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact ihb nextIdx
    | adt id rs ts cs trs =>
      simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only
      by_cases h : tyId = id
      · subst h; simp only [beq_self_eq_true, ↓reduceIte]
        cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => exact ⟨rfl, .rfl⟩ | some vTys => exact hlist pre C_i post nextIdx vTys ih
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]; exact ⟨by simp, .rfl⟩
    | ref _ _ kd => cases kd <;> (simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only; exact ⟨rfl, .rfl⟩)
    | _ => simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only; exact ⟨rfl, .rfl⟩
  | array et pre C_i post ih =>
    intro nextIdx τ; induction τ generalizing nextIdx with
    | pattern b _ ihb => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact ihb nextIdx
    | array el _ | slice el =>
      simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      simpa only [List.map_append, List.map_cons, List.map_const'] using
        hlist pre C_i post nextIdx (List.replicate pre.length el ++ el :: List.replicate post.length el) ih
    | ref _ _ kd => cases kd <;> (simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only; exact ⟨rfl, .rfl⟩)
    | _ => simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only; exact ⟨rfl, .rfl⟩
  | slice et pre C_i post ih =>
    intro nextIdx τ; induction τ generalizing nextIdx with
    | pattern b _ ihb => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact ihb nextIdx
    | array el _ | slice el =>
      simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      simpa only [List.map_append, List.map_cons, List.map_const'] using
        hlist pre C_i post nextIdx (List.replicate pre.length el ++ el :: List.replicate post.length el) ih
    | ref _ _ kd => cases kd <;> (simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only; exact ⟨rfl, .rfl⟩)
    | _ => simp only [SymValCtx.plug]; rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only; exact ⟨rfl, .rfl⟩

/-- `AnonValMutPayloads` equals `iprop(emp)` whenever `∀ ℓ, v.containsBorrowMut ℓ = false`. -/
theorem AnonValMutPayloads_emp_of_noBorrowMut {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace) :
    ∀ (v : SymVal), (∀ ℓ, v.containsBorrowMut ℓ = false) → ∀ (τ : SymTy) (v_llbc : LLBCVal),
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc ⊣⊢@{IProp GF}
        iprop(emp) := by
  have hlist : ∀ (vs : List SymVal),
      (∀ v ∈ vs, ∀ τ v_l, AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_l ⊣⊢@{IProp GF} iprop(emp)) →
      ∀ (τs : List SymTy) (vs_l : List LLBCVal),
        AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin vs τs vs_l ⊣⊢@{IProp GF} iprop(emp) := by
    intro vs hih; induction vs with
    | nil => intro τs vs_l; cases τs <;> rw [AnonValMutPayloadsList.eq_def] <;> exact .rfl
    | cons v vs ih =>
      intro τs vs_l; cases τs with
      | nil => rw [AnonValMutPayloadsList.eq_def]; exact .rfl
      | cons t ts =>
        rw [AnonValMutPayloadsList.eq_def]
        exact (BI.sep_congr (hih v (.head _) t _) (ih (fun g hg => hih g (.tail _ hg)) ts _)).trans BI.emp_sep
  intro v hnbm τ v_llbc
  induction v using SymVal.ind generalizing τ v_llbc with
  | borrowMut ℓ₀ _ => exact False.elim (tgt_containsBorrowMut_false_children hnbm)
  | box inner ih =>
    have hf : ∀ ℓ, inner.containsBorrowMut ℓ = false := tgt_containsBorrowMut_false_children hnbm
    induction τ with
    | pattern b _ ihb => rw [AnonValMutPayloads.eq_def]; exact ihb
    | box i => rw [AnonValMutPayloads.eq_def]; exact ih hf i _
    | ref _ _ kd => cases kd <;> (rw [AnonValMutPayloads.eq_def]; dsimp only; exact .rfl)
    | _ => rw [AnonValMutPayloads.eq_def]; dsimp only; exact .rfl
  | tuple fs ih =>
    have hf := tgt_containsBorrowMut_false_children hnbm
    induction τ with
    | pattern b _ ihb => rw [AnonValMutPayloads.eq_def]; exact ihb
    | tuple τs => rw [AnonValMutPayloads.eq_def]; exact hlist fs (fun f hm => ih f hm (hf f hm)) τs _
    | adt id rs ts cs trs =>
      rw [AnonValMutPayloads.eq_def]; dsimp only
      cases structFieldSymTys? krate id rs ts cs trs with
      | none => exact .rfl | some fTys => exact hlist fs (fun f hm => ih f hm (hf f hm)) fTys _
    | ref _ _ kd => cases kd <;> (rw [AnonValMutPayloads.eq_def]; dsimp only; exact .rfl)
    | _ => rw [AnonValMutPayloads.eq_def]; dsimp only; exact .rfl
  | variant tyId vid disc fs ih =>
    have hf := tgt_containsBorrowMut_false_children hnbm
    induction τ with
    | pattern b _ ihb => rw [AnonValMutPayloads.eq_def]; exact ihb
    | adt id rs ts cs trs =>
      rw [AnonValMutPayloads.eq_def]; dsimp only
      by_cases h : (tyId == id) = true
      · simp only [h, ↓reduceIte]
        cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
        | none => exact .rfl | some vTys => exact hlist fs (fun f hm => ih f hm (hf f hm)) vTys _
      · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; exact .rfl
    | ref _ _ kd => cases kd <;> (rw [AnonValMutPayloads.eq_def]; dsimp only; exact .rfl)
    | _ => rw [AnonValMutPayloads.eq_def]; dsimp only; exact .rfl
  | array et es ih =>
    have hf := tgt_containsBorrowMut_false_children hnbm
    induction τ with
    | pattern b _ ihb => rw [AnonValMutPayloads.eq_def]; exact ihb
    | array el _ | slice el =>
      rw [AnonValMutPayloads.eq_def]; exact hlist es (fun f hm => ih f hm (hf f hm)) (es.map fun _ => el) _
    | ref _ _ kd => cases kd <;> (rw [AnonValMutPayloads.eq_def]; dsimp only; exact .rfl)
    | _ => rw [AnonValMutPayloads.eq_def]; dsimp only; exact .rfl
  | slice et es ih =>
    have hf := tgt_containsBorrowMut_false_children hnbm
    induction τ with
    | pattern b _ ihb => rw [AnonValMutPayloads.eq_def]; exact ihb
    | array el _ | slice el =>
      rw [AnonValMutPayloads.eq_def]; exact hlist es (fun f hm => ih f hm (hf f hm)) (es.map fun _ => el) _
    | ref _ _ kd => cases kd <;> (rw [AnonValMutPayloads.eq_def]; dsimp only; exact .rfl)
    | _ => rw [AnonValMutPayloads.eq_def]; dsimp only; exact .rfl
  | loanShr _ _ _ | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
  | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    rw [AnonValMutPayloads_emp_of_leaf env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin trivial τ v_llbc]
    exact .rfl

/-- `OwnValShrOnly` invariance across ghost alpha-evacuation `(σ_new ↦ σ_old)` on `Γ_symB`. -/
theorem OwnValShrOnly_evacuatePlainSym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (σ_new σ_old : SymId) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      OwnValShrOnly env L (Γ_symB.renamePlainSym σ_new σ_old) S γt F v τ ⊣⊢@{IProp GF}
        OwnValShrOnly env L Γ_symB S γt F v τ := by
  have hno_cb : ∀ u : SymVal, u.hasNoSymB = true → ∀ σ, u.containsSymB σ = false := fun _ hu σ => tgt_hasNoSymB_imp_containsSymB_false hu σ
  have hfalse : ∀ (allowSymB : Bool) (F : BorShrFracMap) (u : SymVal) (τ₀ : SymTy),
      allowSymB = false → u.hasNoSymB = true →
      ownValShrOnlyCore env L (Γ_symB.renamePlainSym σ_new σ_old) S γt allowSymB F (u.renamePlainSym σ_new σ_old) τ₀ ⊣⊢@{IProp GF}
        ownValShrOnlyCore env L Γ_symB S γt allowSymB F u τ₀ := by
    have hlistF : ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy),
        (∀ f ∈ fs, ∀ F' τ', f.hasNoSymB = true →
          ownValShrOnlyCore env L (Γ_symB.renamePlainSym σ_new σ_old) S γt false F' (f.renamePlainSym σ_new σ_old) τ' ⊣⊢@{IProp GF}
            ownValShrOnlyCore env L Γ_symB S γt false F' f τ') →
        (∀ f ∈ fs, f.hasNoSymB = true) →
        ownValShrOnlyListCore env L (Γ_symB.renamePlainSym σ_new σ_old) S γt false F k (fs.map (SymVal.renamePlainSym σ_new σ_old)) τs ⊣⊢@{IProp GF}
          ownValShrOnlyListCore env L Γ_symB S γt false F k fs τs := by
      intro F k fs; induction fs generalizing k with
      | nil => intro τs _ _; rw [List.map_nil, ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact .rfl
      | cons f gs ihg =>
        intro τs hih hnb; cases τs with
        | nil => rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact .rfl
        | cons t ts =>
          simp only [List.map_cons]; rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
          exact BI.sep_congr (hih f (.head _) (F.atIdx k) t (hnb f (.head _)))
            (ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) (fun z hz => hnb z (.tail _ hz)))
    intro allowSymB F u τ₀ ha hnb; subst ha
    induction u using SymVal.ind generalizing F τ₀ with
    | symB _ _ => simp [SymVal.hasNoSymB] at hnb
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
    | borrowFake _ | sym _ _ | ignored _ =>
      rw [SymVal.renamePlainSym.eq_def, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; exact .rfl
    | borrowShr _ _ | borrowRes _ _ =>
      rw [SymVal.renamePlainSym.eq_def, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; exact .rfl
    | loanShr ℓ snap ih =>
      rw [SymVal.renamePlainSym.eq_def, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases S.get? (L ℓ) with
      | none => exact ih F.atInner τ₀ (by simpa [SymVal.hasNoSymB] using hnb)
      | some e =>
        cases he : e.ownsSnap with
        | false => simp only [he, Bool.false_eq_true, ↓reduceIte]; exact ih F.atInner τ₀ (by simpa [SymVal.hasNoSymB] using hnb)
        | true => simp only [he, ↓reduceIte]; exact .rfl
    | box _ ih =>
      rw [SymVal.renamePlainSym.eq_def, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ₀ with | box i => exact ih F.atInner i (by simpa [SymVal.hasNoSymB] using hnb) | _ => exact .rfl
    | borrowMut _ _ ih =>
      rw [SymVal.renamePlainSym.eq_def, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ₀ with
      | ref _ i kd => cases kd with | Shared => exact .rfl | Mut => exact ih F.atInner i (by simpa [SymVal.hasNoSymB] using hnb)
      | _ => exact .rfl
    | tuple fs ih =>
      have hnb' : ∀ f ∈ fs, f.hasNoSymB = true := fun f hf => by
        rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb
        cases hfb : f.hasNoSymB with | true => rfl | false => have := hnb ⟨f, hf⟩ (List.mem_attach _ _); simp [hfb] at this
      rw [SymVal.renamePlainSym.eq_def]; dsimp only; rw [osib_map_attach_renamePlainSym, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]
      cases ovsStripPatternsCore τ₀ with
      | tuple τs => exact hlistF F 0 fs τs ih hnb'
      | adt id rs ts cs trs => dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with
        | none => exact .rfl | some fTys => exact hlistF F 0 fs fTys ih hnb'
      | _ => exact .rfl
    | variant tyId vid disc fs ih =>
      have hnb' : ∀ f ∈ fs, f.hasNoSymB = true := fun f hf => by
        rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb
        cases hfb : f.hasNoSymB with | true => rfl | false => have := hnb ⟨f, hf⟩ (List.mem_attach _ _); simp [hfb] at this
      rw [SymVal.renamePlainSym.eq_def]; dsimp only; rw [osib_map_attach_renamePlainSym, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]
      cases ovsStripPatternsCore τ₀ with
      | adt id rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
          | none => exact .rfl | some vTys => exact hlistF F 0 fs vTys ih hnb'
        · exact .rfl
      | _ => exact .rfl
    | array _ es ih =>
      have hnb' : ∀ e ∈ es, e.hasNoSymB = true := fun e he => by
        rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb
        cases hfb : e.hasNoSymB with | true => rfl | false => have := hnb ⟨e, he⟩ (List.mem_attach _ _); simp [hfb] at this
      rw [SymVal.renamePlainSym.eq_def]; dsimp only; rw [osib_map_attach_renamePlainSym, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]
      cases ovsStripPatternsCore τ₀ with
      | array el _ => dsimp only; rw [List.length_map]; exact hlistF F 0 es (List.replicate es.length el) ih hnb'
      | _ => exact .rfl
    | slice _ es ih =>
      have hnb' : ∀ e ∈ es, e.hasNoSymB = true := fun e he => by
        rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb
        cases hfb : e.hasNoSymB with | true => rfl | false => have := hnb ⟨e, he⟩ (List.mem_attach _ _); simp [hfb] at this
      rw [SymVal.renamePlainSym.eq_def]; dsimp only; rw [osib_map_attach_renamePlainSym, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]
      cases ovsStripPatternsCore τ₀ with
      | slice el | array el _ => dsimp only; rw [List.length_map]; exact hlistF F 0 es (List.replicate es.length el) ih hnb'
      | _ => exact .rfl
  have hinner : ∀ (s : SymBInnerSnap) (u : SymVal) (τ₀ : SymTy),
      ownSymBInnerShrOnlyCore env L (Γ_symB.renamePlainSym σ_new σ_old) S γt (s.renamePlainSym σ_new σ_old) (u.renamePlainSym σ_new σ_old) τ₀ ⊣⊢@{IProp GF}
        ownSymBInnerShrOnlyCore env L Γ_symB S γt s u τ₀ := by
    intro s; induction s using SymBInnerSnap.ind with
    | none => intro u τ₀; simp [SymBInnerSnap.renamePlainSym_none]; rw [ownSymBInnerShrOnlyCore.eq_def, ownSymBInnerShrOnlyCore.eq_def]; exact .rfl
    | shr v_in F_in sub hns _ _ ih =>
      intro u τ₀; rw [SymBInnerSnap.renamePlainSym.eq_def, ownSymBInnerShrOnlyCore.eq_def, ownSymBInnerShrOnlyCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ₀ with
      | ref _ i kd => cases kd with
        | Mut => exact .rfl
        | Shared => exact BI.sep_congr (hfalse false F_in v_in i rfl hns) (ih v_in i)
      | _ => exact .rfl
    | fields ss ih =>
      intro u τ₀
      have hlistI : ∀ (xs : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
          (∀ x ∈ xs, ∀ f₀ t₀, ownSymBInnerShrOnlyCore env L (Γ_symB.renamePlainSym σ_new σ_old) S γt (x.renamePlainSym σ_new σ_old) (f₀.renamePlainSym σ_new σ_old) t₀ ⊣⊢@{IProp GF} ownSymBInnerShrOnlyCore env L Γ_symB S γt x f₀ t₀) →
          ownSymBInnerShrOnlyListCore env L (Γ_symB.renamePlainSym σ_new σ_old) S γt (xs.map (SymBInnerSnap.renamePlainSym σ_new σ_old)) (fs.map (SymVal.renamePlainSym σ_new σ_old)) τs ⊣⊢@{IProp GF}
            ownSymBInnerShrOnlyListCore env L Γ_symB S γt xs fs τs := by
        intro xs fs τs hx; induction xs generalizing fs τs with
        | nil => cases fs <;> cases τs <;> rw [ownSymBInnerShrOnlyListCore.eq_def, ownSymBInnerShrOnlyListCore.eq_def] <;> exact .rfl
        | cons x xs ihx =>
          cases fs with | nil => rw [ownSymBInnerShrOnlyListCore.eq_def, ownSymBInnerShrOnlyListCore.eq_def]; exact .rfl | cons f fs =>
          cases τs with | nil => rw [ownSymBInnerShrOnlyListCore.eq_def, ownSymBInnerShrOnlyListCore.eq_def]; exact .rfl | cons t ts =>
            rw [List.map_cons, List.map_cons, ownSymBInnerShrOnlyListCore.eq_def, ownSymBInnerShrOnlyListCore.eq_def]
            exact BI.sep_congr (hx x (.head _) f t) (ihx fs ts fun y hy => hx y (.tail _ hy))
      rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only
      rw [SymBInnerSnap.map_attach_renamePlainSym, ownSymBInnerShrOnlyCore.eq_def, ownSymBInnerShrOnlyCore.eq_def]
      cases u with
      | box inner => rw [SymVal.renamePlainSym.eq_def]; cases ovsStripPatternsCore τ₀ with
        | box i => cases ss with | nil => exact .rfl | cons s xs => cases xs with | nil => exact ih s (.head _) inner i | cons _ _ => exact .rfl
        | _ => exact .rfl
      | borrowMut _ inner => rw [SymVal.renamePlainSym.eq_def]; cases ovsStripPatternsCore τ₀ with
        | ref _ i kd => cases kd with
          | Shared => exact .rfl
          | Mut => cases ss with | nil => exact .rfl | cons s xs => cases xs with | nil => exact ih s (.head _) inner i | cons _ _ => exact .rfl
        | _ => exact .rfl
      | tuple fs => rw [SymVal.renamePlainSym.eq_def]; dsimp only; rw [osib_map_attach_renamePlainSym]; cases ovsStripPatternsCore τ₀ with
        | tuple τs =>
          dsimp only; by_cases hlen : (ss.length == fs.length && fs.length == τs.length) = true
          · simp only [hlen, List.length_map, ↓reduceIte]; exact hlistI ss fs τs ih
          · simp only [Bool.eq_false_iff.mpr hlen, List.length_map, Bool.false_eq_true, ↓reduceIte]; exact .rfl
        | adt id rs ts cs trs =>
          dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with
          | none => exact .rfl
          | some fTys =>
            dsimp only; by_cases hlen : (ss.length == fs.length && fs.length == fTys.length) = true
            · simp only [hlen, List.length_map, ↓reduceIte]; exact hlistI ss fs fTys ih
            · simp only [Bool.eq_false_iff.mpr hlen, List.length_map, Bool.false_eq_true, ↓reduceIte]; exact .rfl
        | _ => exact .rfl
      | variant tyId vid disc fs => rw [SymVal.renamePlainSym.eq_def]; dsimp only; rw [osib_map_attach_renamePlainSym]; cases ovsStripPatternsCore τ₀ with
        | adt id rs ts cs trs =>
          dsimp only; split
          · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
            | none => exact .rfl
            | some vTys =>
              dsimp only; by_cases hlen : (ss.length == fs.length && fs.length == vTys.length) = true
              · simp only [hlen, List.length_map, ↓reduceIte]; exact hlistI ss fs vTys ih
              · simp only [Bool.eq_false_iff.mpr hlen, List.length_map, Bool.false_eq_true, ↓reduceIte]; exact .rfl
          · exact .rfl
        | _ => exact .rfl
      | array _ es => rw [SymVal.renamePlainSym.eq_def]; dsimp only; rw [osib_map_attach_renamePlainSym]; cases ovsStripPatternsCore τ₀ with
        | array el _ =>
          dsimp only; by_cases hlen : (ss.length == es.length) = true
          · simp only [hlen, List.length_map, ↓reduceIte]; exact hlistI ss es (List.replicate es.length el) ih
          · simp only [Bool.eq_false_iff.mpr hlen, List.length_map, Bool.false_eq_true, ↓reduceIte]; exact .rfl
        | _ => exact .rfl
      | slice _ es => rw [SymVal.renamePlainSym.eq_def]; dsimp only; rw [osib_map_attach_renamePlainSym]; cases ovsStripPatternsCore τ₀ with
        | array el _ | slice el =>
          dsimp only; by_cases hlen : (ss.length == es.length) = true
          · simp only [hlen, List.length_map, ↓reduceIte]; exact hlistI ss es (List.replicate es.length el) ih
          · simp only [Bool.eq_false_iff.mpr hlen, List.length_map, Bool.false_eq_true, ↓reduceIte]; exact .rfl
        | _ => exact .rfl
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _
      | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
        rw [SymVal.renamePlainSym.eq_def]; cases ovsStripPatternsCore τ₀ <;> exact .rfl
  intro F v τ; unfold OwnValShrOnly
  induction v using SymVal.ind generalizing F τ with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; exact .rfl
  | symB σ _ =>
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; simp only [↓reduceDIte, SymBValEnv.get?_renamePlainSym]
    cases Γ_symB.get? σ with
    | none => exact .rfl
    | some e => dsimp only [Option.map_some, SymBValEntry.renamePlainSym]; exact BI.sep_congr (hfalse false e.fracMap e.valSym τ rfl e.noSymB) (hinner e.inner e.valSym e.origTy)
  | loanShr ℓ snap ih =>
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases S.get? (L ℓ) with | none => exact ih F.atInner τ | some e =>
      by_cases ho : e.ownsSnap = true
      · simp only [ho, ↓reduceIte]; exact .rfl
      · simp only [ho]; exact ih F.atInner τ
  | box _ ih => rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only; cases ovsStripPatternsCore τ with | box i => exact ih F.atInner i | _ => exact .rfl
  | borrowMut _ _ ih =>
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | ref _ i kd => cases kd with | Shared => exact .rfl | Mut => exact ih F.atInner i
    | _ => exact .rfl
  | tuple fs ih =>
    have hlistT : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' τ', ownValShrOnlyCore env L (Γ_symB.renamePlainSym σ_new σ_old) S γt true F' g τ' ⊣⊢@{IProp GF} ownValShrOnlyCore env L Γ_symB S γt true F' g τ') →
        ownValShrOnlyListCore env L (Γ_symB.renamePlainSym σ_new σ_old) S γt true F k gs τs ⊣⊢@{IProp GF} ownValShrOnlyListCore env L Γ_symB S γt true F k gs τs := by
      intro k gs; induction gs generalizing k with
      | nil => intro τs _; rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact .rfl
      | cons g gs ihg => intro τs h; cases τs with | nil => rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact .rfl | cons t ts =>
        rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact BI.sep_congr (h g (.head _) (F.atIdx k) t) (ihg (k + 1) ts fun z hz => h z (.tail _ hz))
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; cases ovsStripPatternsCore τ with
    | tuple τs => exact hlistT 0 fs τs ih
    | adt id rs ts cs trs =>
      dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with
      | none => exact .rfl
      | some fTys => exact hlistT 0 fs fTys ih
    | _ => exact .rfl
  | variant tyId vid disc fs ih =>
    have hlistT : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' τ', ownValShrOnlyCore env L (Γ_symB.renamePlainSym σ_new σ_old) S γt true F' g τ' ⊣⊢@{IProp GF} ownValShrOnlyCore env L Γ_symB S γt true F' g τ') →
        ownValShrOnlyListCore env L (Γ_symB.renamePlainSym σ_new σ_old) S γt true F k gs τs ⊣⊢@{IProp GF} ownValShrOnlyListCore env L Γ_symB S γt true F k gs τs := by
      intro k gs; induction gs generalizing k with
      | nil => intro τs _; rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact .rfl
      | cons g gs ihg => intro τs h; cases τs with | nil => rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact .rfl | cons t ts =>
        rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact BI.sep_congr (h g (.head _) (F.atIdx k) t) (ihg (k + 1) ts fun z hz => h z (.tail _ hz))
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; cases ovsStripPatternsCore τ with
    | adt id rs ts cs trs =>
      dsimp only; split
      · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
        | none => exact .rfl
        | some vTys => exact hlistT 0 fs vTys ih
      · exact .rfl
    | _ => exact .rfl
  | array _ es ih =>
    have hlistT : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' τ', ownValShrOnlyCore env L (Γ_symB.renamePlainSym σ_new σ_old) S γt true F' g τ' ⊣⊢@{IProp GF} ownValShrOnlyCore env L Γ_symB S γt true F' g τ') →
        ownValShrOnlyListCore env L (Γ_symB.renamePlainSym σ_new σ_old) S γt true F k gs τs ⊣⊢@{IProp GF} ownValShrOnlyListCore env L Γ_symB S γt true F k gs τs := by
      intro k gs; induction gs generalizing k with
      | nil => intro τs _; rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact .rfl
      | cons g gs ihg => intro τs h; cases τs with | nil => rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact .rfl | cons t ts =>
        rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact BI.sep_congr (h g (.head _) (F.atIdx k) t) (ihg (k + 1) ts fun z hz => h z (.tail _ hz))
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; cases ovsStripPatternsCore τ with | array el _ => exact hlistT 0 es (List.replicate es.length el) ih | _ => exact .rfl
  | slice _ es ih =>
    have hlistT : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' τ', ownValShrOnlyCore env L (Γ_symB.renamePlainSym σ_new σ_old) S γt true F' g τ' ⊣⊢@{IProp GF} ownValShrOnlyCore env L Γ_symB S γt true F' g τ') →
        ownValShrOnlyListCore env L (Γ_symB.renamePlainSym σ_new σ_old) S γt true F k gs τs ⊣⊢@{IProp GF} ownValShrOnlyListCore env L Γ_symB S γt true F k gs τs := by
      intro k gs; induction gs generalizing k with
      | nil => intro τs _; rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact .rfl
      | cons g gs ihg => intro τs h; cases τs with | nil => rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact .rfl | cons t ts =>
        rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact BI.sep_congr (h g (.head _) (F.atIdx k) t) (ihg (k + 1) ts fun z hz => h z (.tail _ hz))
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; cases ovsStripPatternsCore τ with | slice el | array el _ => exact hlistT 0 es (List.replicate es.length el) ih | _ => exact .rfl

/-- `OwnValShrOnly` transport across replacing plain `v_old` with plain `w` inside `C_in` (when both
    have `OwnValShrOnly ... = emp`). -/
theorem OwnValShrOnly_replaceInCtx_plain (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {v_old w : SymVal} (hpl_o : ∀ F τ, OwnValShrOnly env L Γ_symB S γt F v_old τ = iprop(emp))
    (hpl_w : ∀ F τ, OwnValShrOnly env L Γ_symB S γt F w τ = iprop(emp)) :
    ∀ (C : SymValCtx) (F : BorShrFracMap) (τ : SymTy),
      OwnValShrOnly env L Γ_symB S γt F (C.plug v_old) τ ⊣⊢@{IProp GF}
        OwnValShrOnly env L Γ_symB S γt F (C.plug w) τ := by
  have hlist : ∀ (F : BorShrFracMap) (k : Nat) (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal) (τs : List SymTy),
      (∀ F' τ', OwnValShrOnly env L Γ_symB S γt F' (C_i.plug v_old) τ' ⊣⊢@{IProp GF}
        OwnValShrOnly env L Γ_symB S γt F' (C_i.plug w) τ') →
      ownValShrOnlyListCore env L Γ_symB S γt true F k (pre ++ C_i.plug v_old :: post) τs ⊣⊢@{IProp GF}
        ownValShrOnlyListCore env L Γ_symB S γt true F k (pre ++ C_i.plug w :: post) τs := by
    intro F k pre C_i post τs hih; induction pre generalizing k τs with
    | nil =>
      cases τs with
      | nil => rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact .rfl
      | cons t ts =>
        rw [List.nil_append, List.nil_append, ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
        unfold OwnValShrOnly at hih
        exact BI.sep_congr (hih (F.atIdx k) t) .rfl
    | cons p ps ih =>
      cases τs with
      | nil => rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; exact .rfl
      | cons t ts =>
        rw [List.cons_append, List.cons_append, ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
        exact BI.sep_congr .rfl (ih (k + 1) ts)
  intro C; induction C with
  | hole => intro F τ; dsimp only [SymValCtx.plug]; rw [hpl_o F τ, hpl_w F τ]; exact .rfl
  | box C_i ih =>
    intro F τ; unfold OwnValShrOnly; rw [SymValCtx.plug, SymValCtx.plug, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    unfold OwnValShrOnly at ih
    cases ovsStripPatternsCore τ with | box i => exact ih F.atInner i | _ => exact .rfl
  | borrowMut _ C_i ih =>
    intro F τ; unfold OwnValShrOnly; rw [SymValCtx.plug, SymValCtx.plug, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    unfold OwnValShrOnly at ih
    cases ovsStripPatternsCore τ with
    | ref _ i kd => cases kd with | Shared => exact .rfl | Mut => exact ih F.atInner i
    | _ => exact .rfl
  | loanShr ℓ C_i ih =>
    intro F τ; unfold OwnValShrOnly; rw [SymValCtx.plug, SymValCtx.plug, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    unfold OwnValShrOnly at ih
    cases S.get? (L ℓ) with | none => exact ih F.atInner τ | some e =>
      cases he : e.ownsSnap with
      | false => simp only [he, Bool.false_eq_true, ↓reduceIte]; exact ih F.atInner τ
      | true => simp only [he, ↓reduceIte]; exact .rfl
  | tuple pre C_i post ih =>
    intro F τ; unfold OwnValShrOnly; rw [SymValCtx.plug, SymValCtx.plug, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]
    cases ovsStripPatternsCore τ with
    | tuple τs => exact hlist F 0 pre C_i post τs ih
    | adt id rs ts cs trs => dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with | none => exact .rfl | some fTys => exact hlist F 0 pre C_i post fTys ih
    | _ => exact .rfl
  | variant tyId vid disc pre C_i post ih =>
    intro F τ; unfold OwnValShrOnly; rw [SymValCtx.plug, SymValCtx.plug, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]
    cases ovsStripPatternsCore τ with
    | adt id rs ts cs trs =>
      dsimp only; split
      · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with | none => exact .rfl | some vTys => exact hlist F 0 pre C_i post vTys ih
      · exact .rfl
    | _ => exact .rfl
  | array _ pre C_i post ih =>
    intro F τ; unfold OwnValShrOnly; rw [SymValCtx.plug, SymValCtx.plug, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]
    cases ovsStripPatternsCore τ with
    | array el _ =>
      simp only [List.length_append, List.length_cons]
      rw [show pre.length + (post.length + 1) = pre.length + (1 + post.length) by omega]
      exact hlist F 0 pre C_i post (List.replicate (pre.length + (1 + post.length)) el) ih
    | _ => exact .rfl
  | slice _ pre C_i post ih =>
    intro F τ; unfold OwnValShrOnly; rw [SymValCtx.plug, SymValCtx.plug, ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]
    cases ovsStripPatternsCore τ with
    | slice el | array el _ =>
      simp only [List.length_append, List.length_cons]
      rw [show pre.length + (post.length + 1) = pre.length + (1 + post.length) by omega]
      exact hlist F 0 pre C_i post (List.replicate (pre.length + (1 + post.length)) el) ih
    | _ => exact .rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Contextual `EvalSymVal` preservation when `v_old` inside `C_in` is replaced by `w`. -/
theorem evalSymVal_replaceInCtx_pres {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {env_exec env' : SymExecEnv ctx} {σs : List SymId}
    (hstat_eq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
    (hfind : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
    (hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ, snap.containsSym σ = true → ∀ τ₀, env'.vals σ τ₀ = env_exec.vals σ τ₀)
    (henv_pres : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ)
    (hstat_vals : ∀ ℓ τ₀, env'.vals.stat ℓ τ₀ = env_exec.vals.stat ℓ τ₀)
    {v_old w : SymVal}
    (h_hole : ∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v_old τ_sub a_sub →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals w τ_sub a_sub) :
    ∀ (C : SymValCtx), (∀ s ∈ symsInCtx C, s ∉ σs) → ∀ (τ : SymTy) (a : ctx.carrier τ),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (C.plug v_old) τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals (C.plug w) τ a := by
  have hsib : ∀ (xs : List SymVal), (∀ f ∈ xs, ∀ s, f.containsSym s = true → s ∉ σs) →
      ∀ f ∈ xs, ∀ s, f.containsSym s = true → ∀ τ₀, env'.vals s τ₀ = env_exec.vals s τ₀ :=
    fun _ hxs f hf s hs τ₀ => henv_pres s (hxs f hf s hs) τ₀
  have hlist : ∀ (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal) (el : SymTy) (as' : List (ctx.carrier el)),
      (∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∉ σs) →
      (∀ f ∈ post, ∀ s, f.containsSym s = true → s ∉ σs) →
      (∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
        EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (C_i.plug v_old) τ_sub a_sub →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals (C_i.plug w) τ_sub a_sub) →
      EvalSymValList krate opaqueAdts ctx sglobSig Ω env_exec.vals (pre ++ C_i.plug v_old :: post) el as' →
      EvalSymValList krate opaqueAdts ctx sglobSig Ω' env'.vals (pre ++ C_i.plug w :: post) el as' := by
    intro pre C_i post el as' hpre hpost hih hev; induction pre generalizing as' with
    | nil => cases hev with | cons h1 h2 =>
      exact .cons (hih _ _ h1) (evalSymValList_replaceWithVal_pres hstat_eq hfind hsn h2 (hsib post hpost) hstat_vals)
    | cons p ps ih => cases hev with | cons h1 h2 =>
      exact .cons (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn h1 (hsib _ hpre p (.head _)) hstat_vals)
        (ih _ (fun g hg => hpre g (.tail _ hg)) h2)
  have htup : ∀ (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal) (τs : List SymTy) (tup : rightProdType (τs.map ctx.carrier)),
      (∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∉ σs) →
      (∀ f ∈ post, ∀ s, f.containsSym s = true → s ∉ σs) →
      (∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
        EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (C_i.plug v_old) τ_sub a_sub →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals (C_i.plug w) τ_sub a_sub) →
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω env_exec.vals (pre ++ C_i.plug v_old :: post) τs tup →
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω' env'.vals (pre ++ C_i.plug w :: post) τs tup := by
    intro pre C_i post τs tup hpre hpost hih hev; induction pre generalizing τs tup with
    | nil =>
      simp only [List.nil_append] at hev ⊢
      cases hev with
      | single h1 => exact .single (hih _ _ h1)
      | cons h1 h2 => exact .cons (hih _ _ h1) (evalSymValTuple_replaceWithVal_pres hstat_eq hfind hsn h2 (hsib _ hpost) hstat_vals)
    | cons p ps ih =>
      simp only [List.cons_append] at hev ⊢
      have hlen := tgt_evalSymValTuple_len_eq hev
      cases τs with
      | nil => simp at hlen
      | cons t ts =>
        cases ts with
        | nil => simp at hlen
        | cons t' ts' =>
          rcases hhd : ps ++ C_i.plug v_old :: post with _ | ⟨y, ys⟩
          · simp at hhd
          · rw [hhd] at hev
            cases hev with
            | cons h1 h2 =>
              rw [← hhd] at h2
              rcases hhd_w : ps ++ C_i.plug w :: post with _ | ⟨y_w, ys_w⟩
              · simp at hhd_w
              · refine .cons (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn h1 (hsib _ hpre p (.head _)) hstat_vals) ?_
                rw [← hhd_w]; exact ih (t' :: ts') _ (fun g hg => hpre g (.tail _ hg)) h2
  intro C hC τ a hev
  induction C generalizing τ a with
    | hole => exact h_hole τ a hev
    | box C_i ih =>
      have hev_box : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals ((SymValCtx.box C_i).plug v_old) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals ((SymValCtx.box C_i).plug w) τ₀ a₀ := by
        intro τ₀; induction τ₀ with
        | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
        | box i => intro a₀ h; cases h with | box hi => exact .box (ih (by simpa [symsInCtx, collectInCtx] using hC) _ _ hi)
        | _ => intro a₀ h; cases h
      exact hev_box τ a hev
    | borrowMut ℓ C_i ih =>
      have hev_bm : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals ((SymValCtx.borrowMut ℓ C_i).plug v_old) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals ((SymValCtx.borrowMut ℓ C_i).plug w) τ₀ a₀ := by
        intro τ₀; induction τ₀ with
        | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
        | ref _ i kd => intro a₀ h; cases kd with | Shared => cases h | Mut => cases h with | borrowMut hi => exact .borrowMut (ih (by simpa [symsInCtx, collectInCtx] using hC) _ _ hi)
        | _ => intro a₀ h; cases h
      exact hev_bm τ a hev
    | loanShr ℓ C_i ih =>
      have hev_ls : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals ((SymValCtx.loanShr ℓ C_i).plug v_old) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals ((SymValCtx.loanShr ℓ C_i).plug w) τ₀ a₀ := by
        intro τ₀; induction τ₀ with
        | pattern _ _ ihp =>
          intro a₀ h; cases h with
          | pattern hb he => exact .pattern (ihp _ hb) he
          | loanShr hi => exact .loanShr (ih (by simpa [symsInCtx, collectInCtx] using hC) _ _ hi)
        | _ =>
          intro a₀ h; cases h with
          | loanShr hi => exact .loanShr (ih (by simpa [symsInCtx, collectInCtx] using hC) _ _ hi)
      exact hev_ls τ a hev
    | tuple pre C_i post ih =>
      have hpre : ∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∉ σs := fun f hf s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩)
      have hpost : ∀ f ∈ post, ∀ s, f.containsSym s = true → s ∉ σs := fun f hf s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩))
      have hC' : ∀ s ∈ symsInCtx C_i, s ∉ σs := fun s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (.tuple (pre ++ C_i.plug v_old :: post)) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals (.tuple (pre ++ C_i.plug w :: post)) τ₀ a₀ from hs τ a hev
      intro τ₀; induction τ₀ with
      | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
      | tuple τs => intro a₀ h; cases h with | tuple ht he ha => exact .tuple (htup pre C_i post τs _ hpre hpost (ih hC') ht) he ha
      | adt _ _ _ _ _ => intro a₀ h; cases h with | structAdt hf ht hp => exact .structAdt hf (htup pre C_i post _ _ hpre hpost (ih hC') ht) hp
      | _ => intro a₀ h; cases h
    | variant tyId vid disc pre C_i post ih =>
      have hpre : ∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∉ σs := fun f hf s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩)
      have hpost : ∀ f ∈ post, ∀ s, f.containsSym s = true → s ∉ σs := fun f hf s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩))
      have hC' : ∀ s ∈ symsInCtx C_i, s ∉ σs := fun s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (.variant tyId vid disc (pre ++ C_i.plug v_old :: post)) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals (.variant tyId vid disc (pre ++ C_i.plug w :: post)) τ₀ a₀ from hs τ a hev
      intro τ₀; induction τ₀ with
      | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
      | adt _ _ _ _ _ => intro a₀ h; cases h with | enumAdt hf ht hp => exact .enumAdt hf (htup pre C_i post _ _ hpre hpost (ih hC') ht) hp
      | _ => intro a₀ h; cases h
    | array et pre C_i post ih =>
      have hpre : ∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∉ σs := fun f hf s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩)
      have hpost : ∀ f ∈ post, ∀ s, f.containsSym s = true → s ∉ σs := fun f hf s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩))
      have hC' : ∀ s ∈ symsInCtx C_i, s ∉ σs := fun s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (.array et (pre ++ C_i.plug v_old :: post)) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals (.array et (pre ++ C_i.plug w :: post)) τ₀ a₀ from hs τ a hev
      intro τ₀; induction τ₀ with
      | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
      | array el len => intro a₀ h; cases h with | array ht hl he => exact .array ht (by simpa using hl) (hlist pre C_i post el _ hpre hpost (ih hC') he)
      | slice el => intro a₀ h; cases h with | arrayAsSlice ht he => exact .arrayAsSlice ht (hlist pre C_i post el _ hpre hpost (ih hC') he)
      | _ => intro a₀ h; cases h
    | slice et pre C_i post ih =>
      have hpre : ∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∉ σs := fun f hf s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩)
      have hpost : ∀ f ∈ post, ∀ s, f.containsSym s = true → s ∉ σs := fun f hf s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩))
      have hC' : ∀ s ∈ symsInCtx C_i, s ∉ σs := fun s hs => hC s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))
      suffices hs : ∀ (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
          EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals (.slice et (pre ++ C_i.plug v_old :: post)) τ₀ a₀ →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals (.slice et (pre ++ C_i.plug w :: post)) τ₀ a₀ from hs τ a hev
      intro τ₀; induction τ₀ with
      | pattern _ _ ihp => intro a₀ h; cases h with | pattern hb he => exact .pattern (ihp _ hb) he
      | slice el => intro a₀ h; cases h with | slice ht he => exact .slice ht (hlist pre C_i post el _ hpre hpost (ih hC') he)
      | array el len => intro a₀ h; cases h with | sliceAsArray ht hl he => exact .sliceAsArray ht (by simpa using hl) (hlist pre C_i post el _ hpre hpost (ih hC') he)
      | _ => intro a₀ h; cases h

/-- Mode-A Branch-3 `AnonValMutPayloads` wand transport hypothesis across replacing `v_old`
    with `w` inside `C_in` of an anonymous `.borrowMut ℓ (C_in.plug v_old)`. -/
noncomputable def AnonBranch3WandTransport {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes slotRes' : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω : SymState) (env_exec env' : SymExecEnv sc.ctx) (v_old w : SymVal) : Prop :=
  ∀ (ℓ : LLBC.Loan) (C_in : SymValCtx) (τ_in : SymTy) (v_l : LLBCVal) (a_in : sc.ctx.carrier τ_in),
    C_in.insideLoanShr = false →
    (∀ s ∈ symsInCtx C_in, s ∈ Ω.allSyms) →
    (∀ s τ₀, (v_old = .sym s τ₀ ∨ v_old = .symB s τ₀) → s ∉ symsInCtx C_in ∧ s ∉ symBsInCtx C_in) →
    EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (C_in.plug v_old) τ_in a_in →
    (∀ τ a, slotRes (.loan ℓ) τ a ⊢@{IProp GF} slotRes' (.loan ℓ) τ a) →
    isUnsizedTarget sc.env τ_in = false → sc.env.resolve? τ_in = none →
    (∀ τ_sub, symValCtxHoleTy? sc.env.krate C_in τ_in = some τ_sub →
      ∀ σ τ_old, v_old = .sym σ τ_old → τ_sub.eqUpToErasedRegions τ_old = true) →
    (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
        (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
        (vals_symB' : SymValEnv sc.ctx) (F_w : BorShrFracMap),
      ⌜(∀ ℓ₀, (C_in.plug v_old).containsLoan ℓ₀ = true → L' ℓ₀ = L ℓ₀) ∧
       (∀ s τ₀, symValContainsSymTy s τ₀ (C_in.plug v_old) →
         OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' env_exec.vals s τ₀) ∧
       (∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug v_old) → Γ_symB'.get? σ₀ = some e₀ →
         e₀.origTy = τ_b ∧
         (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
           OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' s τ₀) ∧
         ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
           env_exec.vals σ₀ τ_b = some a_b ∧
           EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) vals_symB' e₀.valSym τ_b a_b)⌝ -∗
      OwnValLoanFrac sc.env L' Γ' Γ_symB' S' γt F_w (C_in.plug v_old) τ_in v_l -∗
      LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes U (.loan ℓ) τ_in a_in ∗
        OwnValShrOnly sc.env L' Γ_symB' S' γt F_w (C_in.plug v_old) τ_in) ⊢@{IProp GF}
    (∀ (L'' : LLBC.Loan → LLBC.Loan) (Γ'' : SymValTypedEnv T GF Eff pc)
        (Γ_symB'' : SymBValEnv) (S'' : ShrLoanPin T GF Eff pc)
        (vals_symB'' : SymValEnv sc.ctx) (F_w : BorShrFracMap),
      ⌜(∀ ℓ₀, (C_in.plug w).containsLoan ℓ₀ = true → L'' ℓ₀ = L ℓ₀) ∧
       (∀ s τ₀, symValContainsSymTy s τ₀ (C_in.plug w) →
         OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' env'.vals s τ₀) ∧
       (∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug w) → Γ_symB''.get? σ₀ = some e₀ →
         e₀.origTy = τ_b ∧
         (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
           OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' vals_symB'' s τ₀) ∧
         ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
           env'.vals σ₀ τ_b = some a_b ∧
           EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) vals_symB'' e₀.valSym τ_b a_b)⌝ -∗
      OwnValLoanFrac sc.env L'' Γ'' Γ_symB'' S'' γt F_w (C_in.plug w) τ_in v_l -∗
      LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes' U (.loan ℓ) τ_in a_in ∗
        OwnValShrOnly sc.env L'' Γ_symB'' S'' γt F_w (C_in.plug w) τ_in)

/-- Mode-A Branch-3 `AnonValMutPayloads` wand transport hypothesis strengthened with
    `SymValEnv.StatTypeUniq` (`[P1-B107-2]`, eliminating `AnonBranch3SymBExtShrCompat`). -/
noncomputable def AnonBranch3WandTransportStatUniq {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes slotRes' : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω : SymState) (env_exec env' : SymExecEnv sc.ctx) (v_old w : SymVal) : Prop :=
  ∀ (ℓ : LLBC.Loan) (C_in : SymValCtx) (τ_in : SymTy) (v_l : LLBCVal) (a_in : sc.ctx.carrier τ_in),
    C_in.insideLoanShr = false →
    (∀ s ∈ symsInCtx C_in, s ∈ Ω.allSyms) →
    (∀ s τ₀, (v_old = .sym s τ₀ ∨ v_old = .symB s τ₀) → s ∉ symsInCtx C_in ∧ s ∉ symBsInCtx C_in) →
    EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (C_in.plug v_old) τ_in a_in →
    (∀ τ a, slotRes (.loan ℓ) τ a ⊢@{IProp GF} slotRes' (.loan ℓ) τ a) →
    isUnsizedTarget sc.env τ_in = false → sc.env.resolve? τ_in = none →
    (∀ τ_sub, symValCtxHoleTy? sc.env.krate C_in τ_in = some τ_sub →
      ∀ σ τ_old, v_old = .sym σ τ_old → τ_sub.eqUpToErasedRegions τ_old = true) →
    (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
        (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
        (vals_symB' : SymValEnv sc.ctx) (F_w : BorShrFracMap),
      ⌜(∀ ℓ₀, (C_in.plug v_old).containsLoan ℓ₀ = true → L' ℓ₀ = L ℓ₀) ∧
       (∀ s τ₀, symValContainsSymTy s τ₀ (C_in.plug v_old) →
         OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' env_exec.vals s τ₀) ∧
       (∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug v_old) → Γ_symB'.get? σ₀ = some e₀ →
         e₀.origTy = τ_b ∧
         (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
           OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' s τ₀) ∧
         ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
           env_exec.vals σ₀ τ_b = some a_b ∧
           EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) vals_symB' e₀.valSym τ_b a_b) ∧
       vals_symB'.StatTypeUniq⌝ -∗
      OwnValLoanFrac sc.env L' Γ' Γ_symB' S' γt F_w (C_in.plug v_old) τ_in v_l -∗
      LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes U (.loan ℓ) τ_in a_in ∗
        OwnValShrOnly sc.env L' Γ_symB' S' γt F_w (C_in.plug v_old) τ_in) ⊢@{IProp GF}
    (∀ (L'' : LLBC.Loan → LLBC.Loan) (Γ'' : SymValTypedEnv T GF Eff pc)
        (Γ_symB'' : SymBValEnv) (S'' : ShrLoanPin T GF Eff pc)
        (vals_symB'' : SymValEnv sc.ctx) (F_w : BorShrFracMap),
      ⌜(∀ ℓ₀, (C_in.plug w).containsLoan ℓ₀ = true → L'' ℓ₀ = L ℓ₀) ∧
       (∀ s τ₀, symValContainsSymTy s τ₀ (C_in.plug w) →
         OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' env'.vals s τ₀) ∧
       (∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (C_in.plug w) → Γ_symB''.get? σ₀ = some e₀ →
         e₀.origTy = τ_b ∧
         (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
           OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ'' vals_symB'' s τ₀) ∧
         ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
           env'.vals σ₀ τ_b = some a_b ∧
           EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) vals_symB'' e₀.valSym τ_b a_b) ∧
       vals_symB''.StatTypeUniq⌝ -∗
      OwnValLoanFrac sc.env L'' Γ'' Γ_symB'' S'' γt F_w (C_in.plug w) τ_in v_l -∗
      LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes' U (.loan ℓ) τ_in a_in ∗
        OwnValShrOnly sc.env L'' Γ_symB'' S'' γt F_w (C_in.plug w) τ_in)

/-- Transport `AnonValMutPayloads` across replacing `v_old` with `w` inside `C` (`C.insideLoanShr = false`). -/
theorem anonValMutPayloads_replaceInCtx {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes slotRes' : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (placePin : BackSlotKey → List MrPlace)
    {Ω Ω' : SymState} {env_exec env' : SymExecEnv sc.ctx} {σs : List SymId}
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    (hstat_eq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
    (hfind : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
    (hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ, snap.containsSym σ = true → ∀ τ₀, env'.vals σ τ₀ = env_exec.vals σ τ₀)
    (henv_pres : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ)
    (hstat_vals : ∀ ℓ τ₀, env'.vals.stat ℓ τ₀ = env_exec.vals.stat ℓ τ₀)
    (hio_eq : env'.innerOrigin = env_exec.innerOrigin)
    (hsr_loan : ∀ ℓ ∈ Ω.allLoans, ∀ τ a, slotRes (.loan ℓ) τ a ⊢@{IProp GF} slotRes' (.loan ℓ) τ a)
    {v_old w : SymVal}
    (hnbm_o : ∀ ℓ, v_old.containsBorrowMut ℓ = false) (hnbm_w : ∀ ℓ, w.containsBorrowMut ℓ = false)
    (h_hole : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_old τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_sub a_sub)
    (hbr3 : AnonBranch3WandTransportStatUniq sc L γt slotRes slotRes' U Ω env_exec env' v_old w) :
    ∀ (C : SymValCtx), C.insideLoanShr = false →
      (∀ s ∈ symsInCtx C, s ∈ Ω.allSyms) →
      (∀ ℓ ∈ loansInCtx C, ℓ ∈ Ω.allLoans) →
      (∀ s τ₀, (v_old = .sym s τ₀ ∨ v_old = .symB s τ₀) → s ∉ symsInCtx C ∧ s ∉ symBsInCtx C) →
      ∀ (τ : SymTy) (v_llbc : LLBCVal),
        (∀ τ_sub, symValCtxHoleTy? sc.env.krate C τ = some τ_sub →
          ∀ σ τ_old, v_old = .sym σ τ_old → τ_sub.eqUpToErasedRegions τ_old = true) →
        AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin (C.plug v_old) τ v_llbc ⊢@{IProp GF}
          AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes' U sc.opaqueAdts sc.sglobSig Ω' env' placePin (C.plug w) τ v_llbc := by
  have hsib : ∀ (vs : List SymVal),
      (∀ f ∈ vs, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms) →
      (∀ f ∈ vs, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans) →
      ∀ (f : SymVal), f ∈ vs → ∀ τ' v_l,
        AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin f τ' v_l ⊢@{IProp GF}
          AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes' U sc.opaqueAdts sc.sglobSig Ω' env' placePin f τ' v_l := by
    intro vs hvs_s hvs_l f hf τ' v_l
    exact AnonValMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt U sc.opaqueAdts sc.sglobSig τ' v_l
      (fun _ _ => rfl) (fun ℓ τ a hl => hsr_loan ℓ (hvs_l f hf ℓ hl) τ a)
      (fun u τ_in a_in hus _ _ hev => evalSymVal_replaceWithVal_pres hstat_eq hfind hsn hev
        (fun s hs τ₀ => henv_pres s (fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp (hvs_s f hf s (hus s hs)))) τ₀) hstat_vals)
      (fun s τ₀ hs => henv_pres s (fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp (hvs_s f hf s hs))) τ₀)
      (fun σ₀ τ_b a_b hb heq => (henv_pres σ₀ (fun hm => hfresh_σs σ₀ hm ((mem_allSyms_iff_containsSym Ω σ₀).mp
        (hvs_s f hf σ₀ (val_containsSym_of_containsSymB f (os_containsSymB_of_symValContains hb))))) τ_b).symm.trans heq)
      (fun _ _ _ _ _ => hio_eq ▸ .rfl)
  have hlist_step : ∀ (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal) (τs : List SymTy),
      (∀ τ' v_l, τs[pre.length]? = some τ' →
        AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin (C_i.plug v_old) τ' v_l ⊢@{IProp GF}
          AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes' U sc.opaqueAdts sc.sglobSig Ω' env' placePin (C_i.plug w) τ' v_l) →
      (∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms) →
      (∀ f ∈ post, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms) →
      (∀ f ∈ pre, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans) →
      (∀ f ∈ post, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans) →
      ∀ (vs_l : List LLBCVal),
        AnonValMutPayloadsList sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin (pre ++ C_i.plug v_old :: post) τs vs_l ⊢@{IProp GF}
          AnonValMutPayloadsList sc.env sc.ctx sc.bridge L γt slotRes' U sc.opaqueAdts sc.sglobSig Ω' env' placePin (pre ++ C_i.plug w :: post) τs vs_l := by
    intro pre C_i post τs hih hps hpq hpl hql vs_l
    revert τs hih hps hpl vs_l
    induction pre with
    | nil =>
      intro τs hih hps hpl vs_l
      cases τs with
      | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; exact .rfl
      | cons t ts =>
        simp only [List.nil_append]; rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
        refine BI.sep_mono (hih t _ rfl) ?_
        clear hih; generalize vs_l.tail = vs_tl; induction post generalizing ts vs_tl with
        | nil => cases ts <;> rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def] <;> try exact .rfl
        | cons q qs ihq =>
          cases ts with
          | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
          | cons t' ts' =>
            rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
            exact BI.sep_mono (hsib (q :: qs) hpq hql q (.head _) t' _)
              (ihq (fun z hz => hpq z (.tail _ hz)) (fun z hz => hql z (.tail _ hz)) ts' _)
    | cons p ps ihp =>
      intro τs hih hps hpl vs_l
      cases τs with
      | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; exact .rfl
      | cons t ts =>
        simp only [List.cons_append]; rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
        exact BI.sep_mono (hsib (p :: ps) hps hpl p (.head _) t _)
          (ihp ts (fun τ' v_l hg => hih τ' v_l hg) (fun z hz => hps z (.tail _ hz)) (fun z hz => hpl z (.tail _ hz)) _)
  intro C hns hC_s hC_l hnot_ctx τ v_llbc h_hole_erased
  induction C generalizing τ v_llbc with
  | hole =>
    exact (AnonValMutPayloads_emp_of_noBorrowMut sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin v_old hnbm_o τ v_llbc).1.trans
      (AnonValMutPayloads_emp_of_noBorrowMut sc.env sc.ctx sc.bridge L γt slotRes' U sc.opaqueAdts sc.sglobSig Ω' env' placePin w hnbm_w τ v_llbc).2
  | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
  | box C_i ih =>
    have h1 := ih hns (by simpa [symsInCtx, collectInCtx] using hC_s) (by simpa [loansInCtx, collectInCtx] using hC_l)
      (by simpa [symsInCtx, symBsInCtx, collectInCtx] using hnot_ctx)
    induction τ with
    | pattern b _ ihp =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact ihp (fun τ_sub hs => h_hole_erased τ_sub (by rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (by intro h; cases h) (by intro _ _ h; cases h)]; exact hs))
    | box τ_in =>
      rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact h1 τ_in _ (fun τ_sub hs => h_hole_erased τ_sub (by simpa [symValCtxHoleTy?, ovsStripPatternsCore] using hs))
    | ref _ _ kd => cases kd <;> simp only [SymValCtx.plug] <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | borrowMut ℓ C_in _ =>
    have hns_in : C_in.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    have hCin_s : ∀ s ∈ symsInCtx C_in, s ∉ σs := fun s hs hm =>
      hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp (hC_s s (by simpa [symsInCtx, collectInCtx] using hs)))
    have hℓ_in : ℓ ∈ Ω.allLoans := hC_l ℓ (by simp [loansInCtx, collectInCtx])
    have hev_ctx : ∀ τ_in (a_in : sc.ctx.carrier τ_in),
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (C_in.plug v_old) τ_in a_in →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals (C_in.plug w) τ_in a_in :=
      fun τ_in a_in h => evalSymVal_replaceInCtx_pres hstat_eq hfind hsn henv_pres hstat_vals h_hole C_in hCin_s τ_in a_in h
    have hpins : ∀ τ_in,
        NestedInnerAddrPins krate L env_exec.innerOrigin placePin ℓ (fun _ => 0) (C_in.plug v_old) τ_in ⊢@{IProp GF}
          NestedInnerAddrPins krate L env'.innerOrigin placePin ℓ (fun _ => 0) (C_in.plug w) τ_in := fun τ_in => by
      unfold NestedInnerAddrPins; rw [hio_eq]
      exact (nestedInnerAddrPinsStep_replaceInCtx (GF := GF) (krate := krate) (L := L) (io := env_exec.innerOrigin) (placePin := placePin) (ℓ_outer := ℓ) hnbm_o hnbm_w C_in (fun _ => 0) τ_in).2.1
    induction τ with
    | pattern b _ ihp =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact ihp (fun τ_sub hs => h_hole_erased τ_sub (by rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (by intro h; cases h) (by intro _ _ h; cases h)]; exact hs))
    | ref _ τ_in kd => cases kd with
      | Shared => simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      | Mut =>
        rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
        cases hunsz : isUnsizedTarget sc.env τ_in with
        | true =>
          simp only [↓reduceIte]; iintro ⟨%a_in, %⟨he, hb⟩, Hp⟩
          iexists a_in; isplitr; · { ipureintro; exact ⟨hev_ctx τ_in a_in he, hb⟩ }; iapply hpins τ_in; iexact Hp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hr : sc.env.resolve? τ_in with
          | some H =>
            iintro ⟨%a_in, %p_loc, %⟨he, hb⟩, #Ha, Hpl, Hp⟩
            iexists a_in, p_loc; isplitr; · { ipureintro; exact ⟨hev_ctx τ_in a_in he, hb⟩ }
            isplitr
            · iexact Ha
            isplitl [Hpl]
            · iexact Hpl
            iapply hpins τ_in; iexact Hp
          | none =>
            let v_l := match v_llbc with | .borrowMut _ vi => vi | _ => .unit
            iintro ⟨%a_in, %⟨he, hb⟩, Hw, Hp⟩
            iexists a_in; isplitr; · { ipureintro; exact ⟨hev_ctx τ_in a_in he, hb⟩ }
            isplitl [Hw]
            · ihave Hres := (hbr3 ℓ C_in τ_in v_l a_in hns_in
                  (by simpa [symsInCtx, collectInCtx] using hC_s)
                  (by simpa [symsInCtx, symBsInCtx, collectInCtx] using hnot_ctx)
                  he (hsr_loan ℓ hℓ_in) hunsz hr
                  (fun τ_sub hs => h_hole_erased τ_sub (by simpa [symValCtxHoleTy?, ovsStripPatternsCore] using hs))) $$ Hw
              iexact Hres
            · iapply hpins τ_in; iexact Hp
    | _ => simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | tuple pre C_i post ih =>
    have hps : ∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms := fun f hf s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩)
    have hpq : ∀ f ∈ post, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms := fun f hf s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩))
    have hpl : ∀ f ∈ pre, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun f hf ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_loansInVal_iff ℓ f).mpr hl⟩)
    have hql : ∀ f ∈ post, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun f hf ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_loansInVal_iff ℓ f).mpr hl⟩))
    have h1 := ih hns (fun s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))) (fun ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inl hl)))
      (fun s τ₀ h => let hh := hnot_ctx s τ₀ h; ⟨fun hs => hh.1 (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs)), fun hs => hh.2 (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))⟩)
    induction τ with
    | pattern b _ ihp =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact ihp (fun τ_sub hs => h_hole_erased τ_sub (by rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (by intro h; cases h) (by intro _ _ h; cases h)]; exact hs))
    | tuple τs =>
      rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact hlist_step pre C_i post τs (fun τ' v_l hg => h1 τ' v_l fun τ_sub hs =>
        h_hole_erased τ_sub (by simp [symValCtxHoleTy?, ovsStripPatternsCore, hg, hs])) hps hpq hpl hql _
    | adt id rs ts cs trs =>
      rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
      cases hst : structFieldSymTys? krate id rs ts cs trs with | none => exact .rfl | some fTys =>
        exact hlist_step pre C_i post fTys (fun τ' v_l hg => h1 τ' v_l fun τ_sub hs =>
          h_hole_erased τ_sub (by rw [sc.henv_krate]; simp [symValCtxHoleTy?, ovsStripPatternsCore, hst, hg]; simpa [sc.henv_krate] using hs)) hps hpq hpl hql _
    | ref _ _ kd => cases kd <;> simp only [SymValCtx.plug] <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | variant tyId vid disc pre C_i post ih =>
    have hps : ∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms := fun f hf s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩)
    have hpq : ∀ f ∈ post, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms := fun f hf s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩))
    have hpl : ∀ f ∈ pre, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun f hf ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_loansInVal_iff ℓ f).mpr hl⟩)
    have hql : ∀ f ∈ post, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun f hf ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_loansInVal_iff ℓ f).mpr hl⟩))
    have h1 := ih hns (fun s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))) (fun ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inl hl)))
      (fun s τ₀ h => let hh := hnot_ctx s τ₀ h; ⟨fun hs => hh.1 (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs)), fun hs => hh.2 (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))⟩)
    induction τ with
    | pattern b _ ihp =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact ihp (fun τ_sub hs => h_hole_erased τ_sub (by rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (by intro h; cases h) (by intro _ _ h; cases h)]; exact hs))
    | adt id rs ts cs trs =>
      rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
      by_cases h : (tyId == id) = true
      · simp only [h, ↓reduceIte]; cases hen : enumVariantFieldSymTys? krate id vid disc rs ts cs trs with | none => exact .rfl | some vTys =>
          exact hlist_step pre C_i post vTys (fun τ' v_l hg => h1 τ' v_l fun τ_sub hs =>
            h_hole_erased τ_sub (by rw [sc.henv_krate]; simp [symValCtxHoleTy?, ovsStripPatternsCore, h, hen, hg]; simpa [sc.henv_krate] using hs)) hps hpq hpl hql _
      · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; exact .rfl
    | ref _ _ kd => cases kd <;> simp only [SymValCtx.plug] <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | array et pre C_i post ih =>
    have hps : ∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms := fun f hf s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩)
    have hpq : ∀ f ∈ post, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms := fun f hf s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩))
    have hpl : ∀ f ∈ pre, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun f hf ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_loansInVal_iff ℓ f).mpr hl⟩)
    have hql : ∀ f ∈ post, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun f hf ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_loansInVal_iff ℓ f).mpr hl⟩))
    have h1 := ih hns (fun s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))) (fun ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inl hl)))
      (fun s τ₀ h => let hh := hnot_ctx s τ₀ h; ⟨fun hs => hh.1 (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs)), fun hs => hh.2 (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))⟩)
    induction τ with
    | pattern b _ ihp =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact ihp (fun τ_sub hs => h_hole_erased τ_sub (by rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (by intro h; cases h) (by intro _ _ h; cases h)]; exact hs))
    | array el _ | slice el =>
      rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
      have hm_eq : ∀ u : SymVal, (pre ++ C_i.plug u :: post).map (fun _ => el) =
          List.replicate pre.length el ++ el :: List.replicate post.length el := fun _ => by simp [List.map_const']
      rw [hm_eq v_old, hm_eq w]
      exact hlist_step pre C_i post (List.replicate pre.length el ++ el :: List.replicate post.length el) (fun τ' v_l hg => h1 τ' v_l fun τ_sub hs =>
        h_hole_erased τ_sub (by
          have hτ' : τ' = el := by
            rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self, List.getElem?_cons_zero] at hg
            injection hg with hτ'; exact hτ'.symm
          subst hτ'; simpa [symValCtxHoleTy?, ovsStripPatternsCore] using hs)) hps hpq hpl hql _
    | ref _ _ kd => cases kd <;> simp only [SymValCtx.plug] <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | slice et pre C_i post ih =>
    have hps : ∀ f ∈ pre, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms := fun f hf s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩)
    have hpq : ∀ f ∈ post, ∀ s, f.containsSym s = true → s ∈ Ω.allSyms := fun f hf s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr hs⟩))
    have hpl : ∀ f ∈ pre, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun f hf ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inl ⟨f, hf, (mem_loansInVal_iff ℓ f).mpr hl⟩)
    have hql : ∀ f ∈ post, ∀ ℓ, f.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun f hf ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, hf, (mem_loansInVal_iff ℓ f).mpr hl⟩))
    have h1 := ih hns (fun s hs => hC_s s (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))) (fun ℓ hl => hC_l ℓ (by simp [loansInCtx, collectInCtx]; exact Or.inr (Or.inl hl)))
      (fun s τ₀ h => let hh := hnot_ctx s τ₀ h; ⟨fun hs => hh.1 (by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl hs)), fun hs => hh.2 (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl hs))⟩)
    induction τ with
    | pattern b _ ihp =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact ihp (fun τ_sub hs => h_hole_erased τ_sub (by rw [symValCtxHoleTy?_pattern_of_ne_hole sc.env.krate (by intro h; cases h) (by intro _ _ h; cases h)]; exact hs))
    | array el _ | slice el =>
      rw [SymValCtx.plug, SymValCtx.plug, AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
      have hm_eq : ∀ u : SymVal, (pre ++ C_i.plug u :: post).map (fun _ => el) =
          List.replicate pre.length el ++ el :: List.replicate post.length el := fun _ => by simp [List.map_const']
      rw [hm_eq v_old, hm_eq w]
      exact hlist_step pre C_i post (List.replicate pre.length el ++ el :: List.replicate post.length el) (fun τ' v_l hg => h1 τ' v_l fun τ_sub hs =>
        h_hole_erased τ_sub (by
          have hτ' : τ' = el := by
            rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self, List.getElem?_cons_zero] at hg
            injection hg with hτ'; exact hτ'.symm
          subst hτ'; simpa [symValCtxHoleTy?, ovsStripPatternsCore] using hs)) hps hpq hpl hql _
    | ref _ _ kd => cases kd <;> simp only [SymValCtx.plug] <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem mem_symBsInCtx_implies_mem_symsInCtx {s : SymId} :
    ∀ C : SymValCtx, s ∈ symBsInCtx C → s ∈ symsInCtx C
  | .hole, h => by simp [symBsInCtx, collectInCtx] at h
  | .box C, h | .borrowMut _ C, h | .loanShr _ C, h =>
    by simpa [symBsInCtx, symsInCtx, collectInCtx] using mem_symBsInCtx_implies_mem_symsInCtx C h
  | .tuple pre C post, h | .variant _ _ _ pre C post, h | .array _ pre C post, h | .slice _ pre C post, h => by
    simp only [symBsInCtx, symsInCtx, collectInCtx, List.mem_append, List.mem_flatMap] at h ⊢
    rcases h with (⟨f, hf, hm⟩ | hC) | ⟨f, hf, hm⟩
    · exact Or.inl (Or.inl ⟨f, hf, (mem_symsInVal_iff s f).mpr (val_containsSym_of_containsSymB f ((mem_symBsInVal_iff s f).mp hm))⟩)
    · exact Or.inl (Or.inr (mem_symBsInCtx_implies_mem_symsInCtx C hC))
    · exact Or.inr ⟨f, hf, (mem_symsInVal_iff s f).mpr (val_containsSym_of_containsSymB f ((mem_symBsInVal_iff s f).mp hm))⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem count_symsInCtx_plug (s : SymId) (v : SymVal) (C : SymValCtx) :
    (symsInVal (C.plug v)).count s = (symsInCtx C).count s + (symsInVal v).count s := by
  rw [(symsInVal_plug_perm C v).count_eq, List.count_append]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem uniqueSym_anonCtx_disjoint {Ω : SymState} (huniq : Ω.UniqueSym) {u : LLBC.Unnamed} {v₀ : SymVal}
    (hu : Ω.getAnon? u = some v₀) (C : SymValCtx) {v_old : SymVal} (hpl : C.plug v_old = v₀)
    {s : SymId} {τ₀ : SymTy} (hleaf : v_old = .sym s τ₀ ∨ v_old = .symB s τ₀) :
    s ∉ symsInCtx C ∧ s ∉ symBsInCtx C := by
  have hc1 : s ∉ symsInCtx C := fun hm => by
    have hp1 : 1 ≤ (symsInCtx C).count s := List.count_pos_iff.mpr hm
    have hpv : (symsInVal v_old).count s = 1 := by
      rcases hleaf with rfl | rfl <;> simp [symsInVal, collectInVal]
    have hnd := (nodup_iff_count_le_one Ω.allValSyms).mp huniq s
    rw [SymState.count_allValSyms_eq Ω s] at hnd
    have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (symsInVal p.2).count s)
      ((Ω.getAnon?_eq_some_iff_mem_toList u v₀).mp hu)
    have h2 : (Ω.anons.toList.flatMap fun p => symsInVal p.2).count s =
        (Ω.anons.toList.map fun p => (symsInVal p.2).count s).sum := by simp [count_flatMap_eq_sum]
    have h1' : (symsInVal v₀).count s ≤ (Ω.anons.toList.map fun p => (symsInVal p.2).count s).sum := h1
    rw [← hpl, count_symsInCtx_plug, hpv] at h1'; omega
  exact ⟨hc1, fun hm => hc1 (mem_symBsInCtx_implies_mem_symsInCtx C hm)⟩

/-- Whole-bag `AnonMutPayloads` transport across `t.replaceWithVal? Ω w = some Ω₁` + projection-only `stepE`. -/
theorem anonMutPayloads_replaceTarget {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes slotRes' : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (placePin : BackSlotKey → List MrPlace)
    {Ω Ω₁ : SymState} {env_exec env' : SymExecEnv sc.ctx} {t : SymLoanTarget} {v_old w : SymVal}
    {σs : List SymId} (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (huniqueSym : Ω.UniqueSym) (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    (hnbm_o : ∀ ℓ, v_old.containsBorrowMut ℓ = false) (hnbm_w : ∀ ℓ, w.containsBorrowMut ℓ = false)
    (ht_noShr : t.insideLoanShr = false)
    (hread : t.read? Ω = some v_old) (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (hstat_eq : ∀ ℓ, Ω₁.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
    (hfind : ∀ {ℓ : LLBC.Loan} {t_l : SymReadTarget} {snap : SymVal}, t_l.isHoleTarget = true → t_l.read? Ω = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } ℓ = some t' ∧
        t'.isHoleTarget = true ∧ t'.read? { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } = some (.loanShr ℓ snap))
    (henv_pres : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ)
    (hstat_vals : ∀ ℓ τ₀, env'.vals.stat ℓ τ₀ = env_exec.vals.stat ℓ τ₀)
    (hio_eq : env'.innerOrigin = env_exec.innerOrigin)
    (hsr_loan : ∀ ℓ ∈ Ω.allLoans, ∀ τ a, slotRes (.loan ℓ) τ a ⊢@{IProp GF} slotRes' (.loan ℓ) τ a)
    (h_hole : ∀ (τ_sub : SymTy) (a_sub : sc.ctx.carrier τ_sub),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_old τ_sub a_sub →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } env'.vals w τ_sub a_sub)
    (h_anon_erased : ∀ u₂ C₂ τ_u τ_sub, t = .symHole (.anonHole u₂ C₂) → anonTy? u₂ = some τ_u →
      symValCtxHoleTy? sc.env.krate C₂ τ_u = some τ_sub →
      ∀ σ τ_old, v_old = .sym σ τ_old → τ_sub.eqUpToErasedRegions τ_old = true)
    (hbr3 : AnonBranch3WandTransportStatUniq sc L γt slotRes slotRes' U Ω env_exec env' v_old w) :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    AnonMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads sc.env sc.ctx sc.bridge L γt slotRes' U sc.opaqueAdts sc.sglobSig anonTy? placePin Ω' env' anonApp? llbcAnon := by
  intro Ω'
  have hallSymB_sub : ∀ {σ₀}, σ₀ ∈ Ω.allSymBs → σ₀ ∈ Ω.allSyms := fun h =>
    os_symStateContainsSymB_mem_allSyms ((mem_allSymBs_iff_containsSymB Ω _).mp h)
  have hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t_l : SymReadTarget), t_l.isHoleTarget = true ∧ t_l.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ, snap.containsSym σ = true → ∀ τ₀, env'.vals σ τ₀ = env_exec.vals σ τ₀ := by
    intro snap ⟨ℓ, t_l, _, hr⟩ σ hs τ₀
    refine henv_pres σ (fun hm => hfresh_σs σ hm ?_) τ₀
    cases t_l with
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at *
    | symHole h_l => cases h_l with
      | localHole x C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr
        cases hx : Ω.getLocal? x <;> simp [hx] at hr; rename_i sl; cases sl <;> simp at hr; rename_i v₀
        exact Or.inl ⟨x, v₀, hx, by rw [SymValCtx.extract?_eq_some_iff.mp hr, ← mem_symsInVal_iff]; exact (mem_symsInVal_plug C (.loanShr ℓ snap) σ).mpr (.inr (by simp [symsInVal, collectInVal_loanShr, (mem_symsInVal_iff σ snap).mpr hs]))⟩
      | anonHole u C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr
        cases hu : Ω.getAnon? u <;> simp [hu] at hr; rename_i v₀
        exact Or.inr (Or.inl ⟨u, v₀, hu, by rw [SymValCtx.extract?_eq_some_iff.mp hr, ← mem_symsInVal_iff]; exact (mem_symsInVal_plug C (.loanShr ℓ snap) σ).mpr (.inr (by simp [symsInVal, collectInVal_loanShr, (mem_symsInVal_iff σ snap).mpr hs]))⟩)
    | absHole aid idx C =>
      simp only [SymReadTarget.read?] at hr
      cases hf : Ω.findAbs? aid <;> simp [hf] at hr; rename_i A
      cases he : A.entries[idx]? <;> simp [he] at hr; rename_i e
      rw [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v₀, hv₀, hex⟩
      refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hf, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
      have hvs : v₀.containsSym σ = true := by
        rw [SymValCtx.extract?_eq_some_iff.mp hex, ← mem_symsInVal_iff]
        exact (mem_symsInVal_plug C (.loanShr ℓ snap) σ).mpr (.inr (by simp [symsInVal, collectInVal_loanShr, (mem_symsInVal_iff σ snap).mpr hs]))
      cases e <;> simp [AbsProjEntry.val?] at hv₀ <;> subst hv₀ <;> simpa [AbsProjEntry.containsSym, SymVal.containsSym] using hvs
  have hstat_eq' : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := hstat_eq
  cases t with
  | absHole aid idx C =>
    have han_eq : Ω'.anons = Ω.anons := by
      cases hfa : Ω.findAbs? aid <;> simp [SymLoanTarget.replaceWithVal?, hfa] at hupd
      rename_i A; cases he : A.entries[idx]? <;> simp [he] at hupd; rename_i e
      cases hv : e.loanVal? <;> simp [hv] at hupd
      cases C with
      | hole =>
        simp at hupd
        rcases hupd with ⟨_, _, rfl⟩; rfl
      | _ =>
        simp at hupd
        rcases hupd.2 with ⟨_, _, rfl⟩; rfl
    exact AnonMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt U sc.opaqueAdts sc.sglobSig anonTy?
      (fun _ _ => rfl) (fun ℓ _ τ a => hsr_loan ℓ ‹_› τ a)
      (fun u _ _ hus _ _ hev => evalSymVal_replaceWithVal_pres hstat_eq' hfind hsn hev
        (fun s hs τ₀ => henv_pres s (fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp (hus s hs))) τ₀) hstat_vals)
      (fun s hs τ₀ => henv_pres s (fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp hs)) τ₀)
      (fun σ₀ hmem τ_b a_b heq => (henv_pres σ₀ (fun hm => hfresh_σs σ₀ hm ((mem_allSyms_iff_containsSym Ω σ₀).mp (hallSymB_sub hmem))) τ_b).symm.trans heq)
      (fun _ _ _ _ _ _ => hio_eq ▸ .rfl) han_eq anonApp? llbcAnon
  | symHole h_u =>
    rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, _, _, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
    · have han_eq : Ω'.anons = Ω.anons := rfl
      exact AnonMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt U sc.opaqueAdts sc.sglobSig anonTy?
        (fun _ _ => rfl) (fun ℓ _ τ a => hsr_loan ℓ ‹_› τ a)
        (fun u _ _ hus _ _ hev => evalSymVal_replaceWithVal_pres hstat_eq' hfind hsn hev
          (fun s hs τ₀ => henv_pres s (fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp (hus s hs))) τ₀) hstat_vals)
        (fun s hs τ₀ => henv_pres s (fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mp hs)) τ₀)
        (fun σ₀ hmem τ_b a_b heq => (henv_pres σ₀ (fun hm => hfresh_σs σ₀ hm ((mem_allSyms_iff_containsSym Ω σ₀).mp (hallSymB_sub hmem))) τ_b).symm.trans heq)
        (fun _ _ _ _ _ _ => hio_eq ▸ .rfl) han_eq anonApp? llbcAnon
    · have hp_old := tgt2_extTreeMap_erase_cons_perm Ω.anons hu
      have hp_new := tgt2_extTreeMap_insert_some_perm Ω.anons (C₂.plug w) hu
      unfold AnonMutPayloads
      have han'_eq : Ω'.anons = Ω.anons.insert u₂ (C₂.plug w) := rfl
      rw [han'_eq]
      refine (BigSepL.bigSepL_perm (PROP := IProp GF) hp_old).1.trans (.trans ?_ (BigSepL.bigSepL_perm (PROP := IProp GF) hp_new).2)
      refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
      refine BI.sep_mono ?_ ?_
      · rw [← hrt]; unfold AnonMutSlot
        cases h_au : anonTy? u₂ with
        | none => exact .rfl
        | some τ_u =>
          cases anonApp? u₂ with
          | some _ => exact .rfl
          | none =>
            refine anonValMutPayloads_replaceInCtx sc L γt slotRes slotRes' U placePin hfresh_σs hstat_eq' hfind hsn
              henv_pres hstat_vals hio_eq hsr_loan hnbm_o hnbm_w h_hole hbr3 C₂ ht_noShr ?_ ?_
              (fun s τ₀ hl => uniqueSym_anonCtx_disjoint huniqueSym hu C₂ hrt hl) τ_u (llbcAnon u₂)
              (fun τ_sub hs => h_anon_erased u₂ C₂ τ_u τ_sub rfl h_au hs)
            · intro s hs; exact (mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u₂, v₀, hu, by
                rw [← hrt]; exact (mem_symsInVal_iff s (C₂.plug v_old)).mp ((mem_symsInVal_plug C₂ v_old s).mpr (.inl hs))⟩))
            · intro ℓ hl; exact (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u₂, v₀, hu, by
                rw [← hrt]; exact (mem_loansInVal_iff ℓ (C₂.plug v_old)).mp ((mem_loansInVal_plug C₂ v_old ℓ).mpr (.inl hl))⟩))
      · refine BigSepL.bigSepL_mono fun {_ p} hm => ?_
        let ⟨u, v⟩ := p
        have hg := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
        rw [Std.ExtTreeMap.getElem?_erase] at hg
        by_cases hcmp : compare u₂ u = .eq
        · simp [hcmp] at hg
        · simp only [hcmp, ↓reduceIte] at hg
          have hu_m := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hg)
          unfold AnonMutSlot; cases anonTy? u <;> cases anonApp? u <;> try exact .rfl
          exact AnonValMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt U sc.opaqueAdts sc.sglobSig _ (llbcAnon u)
            (fun _ _ => rfl) (fun ℓ τ a hl => hsr_loan ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu_m, hl⟩))) τ a)
            (fun u' _ _ hus _ _ hev => evalSymVal_replaceWithVal_pres hstat_eq' hfind hsn hev
              (fun s hs τ₀ => henv_pres s (fun hm' => hfresh_σs s hm' (Or.inr (Or.inl ⟨u, v, hu_m, hus s hs⟩))) τ₀) hstat_vals)
            (fun s τ₀ hs => henv_pres s (fun hm' => hfresh_σs s hm' (Or.inr (Or.inl ⟨u, v, hu_m, hs⟩))) τ₀)
            (fun σ₀ τ_b a_b hb heq => (henv_pres σ₀ (fun hm' => hfresh_σs σ₀ hm' (Or.inr (Or.inl ⟨u, v, hu_m, val_containsSym_of_containsSymB v (os_containsSymB_of_symValContains hb)⟩))) τ_b).symm.trans heq)
            (fun _ _ _ _ _ => hio_eq ▸ .rfl)

/-! ## Section 2: `SymBInnerCoherent` Preservation -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Preservation of `SymBInnerCoherent` across `replaceWithVal?` + projection-only `stepE`. -/
theorem symBInnerCoherent_replaceWithVal_pres {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {vals₁ vals₂ : SymValEnv ctx}
    (hstat_eq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
    (hfind : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
    (hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ, snap.containsSym σ = true → ∀ τ₀, vals₂ σ τ₀ = vals₁ σ τ₀)
    (hstat_vals : ∀ ℓ τ₀, vals₂.stat ℓ τ₀ = vals₁.stat ℓ τ₀) :
    ∀ (s : SymBInnerSnap) (v : SymVal) (τ : SymTy),
      (∀ σ₀, s.containsPlainSym σ₀ = true → ∀ τ₀, vals₂ σ₀ τ₀ = vals₁ σ₀ τ₀) →
      SymBInnerCoherent opaqueAdts ctx sglobSig Ω vals₁ s v τ →
      SymBInnerCoherent opaqueAdts ctx sglobSig Ω' vals₂ s v τ := by
  have hlist : ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
      (∀ x ∈ ss, ∀ v₀ τ₀, (∀ σ₀, x.containsPlainSym σ₀ = true → ∀ t₀, vals₂ σ₀ t₀ = vals₁ σ₀ t₀) →
        SymBInnerCoherent opaqueAdts ctx sglobSig Ω vals₁ x v₀ τ₀ →
        SymBInnerCoherent opaqueAdts ctx sglobSig Ω' vals₂ x v₀ τ₀) →
      (∀ x ∈ ss, ∀ σ₀, x.containsPlainSym σ₀ = true → ∀ t₀, vals₂ σ₀ t₀ = vals₁ σ₀ t₀) →
      SymBInnerCoherentList opaqueAdts ctx sglobSig Ω vals₁ ss fs τs →
      SymBInnerCoherentList opaqueAdts ctx sglobSig Ω' vals₂ ss fs τs := by
    intro ss; induction ss with
    | nil => intros fs τs _ _ h; cases fs <;> cases τs <;> rw [SymBInnerCoherentList.eq_def] at h ⊢ <;> exact h
    | cons x xs ih =>
      intro fs τs hih hfr h; cases fs with | nil => rw [SymBInnerCoherentList.eq_def]; trivial | cons f fs =>
        cases τs with | nil => rw [SymBInnerCoherentList.eq_def]; trivial | cons t ts =>
          rw [SymBInnerCoherentList.eq_def] at h ⊢
          exact ⟨hih x (.head _) f t (hfr x (.head _)) h.1,
            ih fs ts (fun y hy => hih y (.tail _ hy)) (fun y hy => hfr y (.tail _ hy)) h.2⟩
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro _ _ _ h; rw [SymBInnerCoherent.eq_def] at h ⊢; exact h
  | shr v_in F_in sub hns hnl hcm ih =>
    intro v τ hfr h
    have hfr' : ∀ σ₀, (v_in.containsSym σ₀ = true ∨ sub.containsPlainSym σ₀ = true) → ∀ τ₀, vals₂ σ₀ τ₀ = vals₁ σ₀ τ₀ :=
      fun σ₀ h0 τ₀ => hfr σ₀ (by rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_true]; exact h0) τ₀
    cases hτ : ovsStripPatternsCore τ with
    | ref _ innerTy kd => cases kd with
      | Mut => rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢; rw [hτ] at h ⊢; exact h
      | Shared =>
        rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢; rw [hτ] at h ⊢; dsimp only at h ⊢
        refine ⟨?_, ih v_in innerTy (fun σ₀ hs => hfr' σ₀ (Or.inr hs)) h.2⟩
        obtain ⟨a_in, ha⟩ := h.1
        exact ⟨a_in, evalSymVal_replaceWithVal_pres hstat_eq hfind hsn ha
          (fun σ₀ hs => hfr' σ₀ (Or.inl hs)) hstat_vals⟩
    | _ => rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢; rw [hτ] at h ⊢; exact h
  | fields ss ih =>
    intro v τ hfr h
    have hfr_mem : ∀ x ∈ ss, ∀ σ₀, x.containsPlainSym σ₀ = true → ∀ t₀, vals₂ σ₀ t₀ = vals₁ σ₀ t₀ :=
      fun x hx σ₀ hs => hfr σ₀ (by rw [SymBInnerSnap.containsPlainSym.eq_def]; exact List.any_eq_true.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, hs⟩)
    cases v with
    | box inner => cases hτ : ovsStripPatternsCore τ with
      | box innerTy =>
        rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢; rw [hτ] at h ⊢; dsimp only at h ⊢
        cases ss with | nil => trivial | cons x xs => cases xs with | nil => exact ih x (.head _) inner innerTy (hfr_mem x (.head _)) h | cons _ _ => trivial
      | _ => rw [SymBInnerCoherent.eq_def]; dsimp only; rw [hτ]; trivial
    | borrowMut _ inner => cases hτ : ovsStripPatternsCore τ with
      | ref _ innerTy kd => cases kd with
        | Shared => rw [SymBInnerCoherent.eq_def]; dsimp only; rw [hτ]; trivial
        | Mut =>
          rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢; rw [hτ] at h ⊢; dsimp only at h ⊢
          cases ss with | nil => trivial | cons x xs => cases xs with | nil => exact ih x (.head _) inner innerTy (hfr_mem x (.head _)) h | cons _ _ => trivial
      | _ => rw [SymBInnerCoherent.eq_def]; dsimp only; rw [hτ]; trivial
    | tuple fs => cases hτ : ovsStripPatternsCore τ with
      | tuple τs =>
        rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢; rw [hτ] at h ⊢; dsimp only at h ⊢
        by_cases hlen : (ss.length == fs.length && fs.length == τs.length) = true
        · simp only [hlen, ↓reduceIte] at h ⊢; exact hlist ss fs τs ih hfr_mem h
        · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte]
      | adt id rs ts cs trs =>
        rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢; rw [hτ] at h ⊢; dsimp only at h ⊢
        cases hst : structFieldSymTys? krate id rs ts cs trs with
        | none => rw [hst] at h; trivial
        | some fTys =>
          rw [hst] at h; dsimp only at h ⊢
          by_cases hlen : (ss.length == fs.length && fs.length == fTys.length) = true
          · simp only [hlen, ↓reduceIte] at h ⊢; exact hlist ss fs fTys ih hfr_mem h
          · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte]
      | _ => rw [SymBInnerCoherent.eq_def]; dsimp only; rw [hτ]; trivial
    | variant tyId vid disc fs => cases hτ : ovsStripPatternsCore τ with
      | adt tyId' rs ts cs trs =>
        rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢; rw [hτ] at h ⊢; dsimp only at h ⊢
        by_cases heq_id : tyId = tyId'
        · subst heq_id; simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
          cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => rw [hen] at h; trivial
          | some vTys =>
            rw [hen] at h; dsimp only at h ⊢
            by_cases hlen : (ss.length == fs.length && fs.length == vTys.length) = true
            · simp only [hlen, ↓reduceIte] at h ⊢; exact hlist ss fs vTys ih hfr_mem h
            · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte]
        · simp only [beq_false_of_ne heq_id, Bool.false_eq_true, ↓reduceIte]
      | _ => rw [SymBInnerCoherent.eq_def]; dsimp only; rw [hτ]; trivial
    | array _ es => cases hτ : ovsStripPatternsCore τ with
      | array el _ =>
        rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢; rw [hτ] at h ⊢; dsimp only at h ⊢
        by_cases hlen : (ss.length == es.length) = true
        · simp only [hlen, ↓reduceIte] at h ⊢; exact hlist ss es _ ih hfr_mem h
        · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte]
      | _ => rw [SymBInnerCoherent.eq_def]; dsimp only; rw [hτ]; trivial
    | slice _ es => cases hτ : ovsStripPatternsCore τ with
      | array el _ | slice el =>
        rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢; rw [hτ] at h ⊢; dsimp only at h ⊢
        by_cases hlen : (ss.length == es.length) = true
        · simp only [hlen, ↓reduceIte] at h ⊢; exact hlist ss es _ ih hfr_mem h
        · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte]
      | _ => rw [SymBInnerCoherent.eq_def]; dsimp only; rw [hτ]; trivial
    | _ => rw [SymBInnerCoherent.eq_def]; dsimp only; try trivial

/-! ## Section 3: `ExpandSymAdtProp`, `ReorgExpandAdtReady`, `ExpandSymBAdtProp`, & Body-Peek Helpers -/

/-- `ReorgExpandAdtReady` side-condition bundle for the 3 borrow-free `.sym` constructors
    (`expandSymBox`, `expandSymTuple`, `expandSymStruct`). -/
def ExpandSymAdtProp (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (_t : SymLoanTarget) (σ : SymId) (τ : SymTy) : Prop :=
  ∀ wit : CharonStateWit sc γt Ω env_exec,
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
    ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ = some H) (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier τ),
      wit.Γ.Binds σ H a_hi ∧ env_exec.vals σ τ = some a_l1 ∧ sc.bridge.rel τ H hres a_l1 a_hi

/-- Derives `ExpandSymAdtProp` from `t.read? Ω = some (.sym σ τ)` for ANY target `t` (`.symHole` or `.absHole`). -/
theorem ExpandSymAdtProp.of_target {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {t : SymLoanTarget} {σ : SymId} {τ : SymTy}
    (hlook : t.read? Ω = some (.sym σ τ)) (hns : ∀ el, τ ≠ .slice el) :
    ExpandSymAdtProp sc γt Ω env_exec t σ τ := fun wit hcoh => by
  have hs : ∀ C₀ : SymValCtx, symValContainsSymTy σ τ (C₀.plug (.sym σ τ)) := fun C₀ => by
    induction C₀ with
    | hole => exact .sym | box _ ih => exact .box ih | borrowMut _ _ ih => exact .borrowMut ih | loanShr _ _ ih => exact .loanShr ih
    | tuple _ _ _ ih => exact .tuple (by simp) ih | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih
    | array _ _ _ _ ih => exact .array (by simp) ih | slice _ _ _ _ ih => exact .slice (by simp) ih
  have hmem : SymStateContainsEnvSymTy Ω σ τ := by
    cases t with
    | symHole h_u => cases h_u with
      | localHole x C =>
        simp only [SymLoanTarget.read?, SymHole.read?] at hlook
        cases hx : Ω.getLocal? x <;> simp [hx] at hlook; rename_i sl; cases sl <;> simp at hlook; rename_i v₀
        rw [SymValCtx.extract?_eq_some_iff] at hlook; exact Or.inl ⟨x, v₀, hx, hlook ▸ hs C⟩
      | anonHole u C =>
        simp only [SymLoanTarget.read?, SymHole.read?] at hlook
        cases hu : Ω.getAnon? u <;> simp [hu] at hlook; rename_i v₀
        rw [SymValCtx.extract?_eq_some_iff] at hlook; exact Or.inr (Or.inl ⟨u, v₀, hu, hlook ▸ hs C⟩)
    | absHole aid idx C =>
      simp only [SymLoanTarget.read?] at hlook
      cases hfa : Ω.findAbs? aid <;> simp [hfa] at hlook; rename_i A
      cases he : A.entries[idx]? <;> simp [he] at hlook; rename_i e
      rw [Option.bind_eq_some_iff] at hlook; rcases hlook with ⟨vr, hvr, hex⟩
      have hpl := SymValCtx.extract?_eq_some_iff.mp hex
      refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, ?_⟩)
      cases e with
      | borrowMut _ _ =>
        simp [AbsProjEntry.loanVal?] at hvr; cases hvr; cases C with
        | borrowMut ℓ' C' => simp [SymValCtx.plug] at hpl; exact Or.inl ⟨_, _, List.mem_of_getElem? he, hpl.2 ▸ hs C'⟩
        | _ => simp [SymValCtx.plug] at hpl
      | loanShr _ _ =>
        simp [AbsProjEntry.loanVal?] at hvr; cases hvr; cases C with
        | loanShr ℓ' C' => simp [SymValCtx.plug] at hpl; exact Or.inr ⟨_, _, List.mem_of_getElem? he, hpl.2 ▸ hs C'⟩
        | _ => simp [SymValCtx.plug] at hpl
      | loanMut _ _ => simp [AbsProjEntry.loanVal?] at hvr; rw [hpl] at hvr; cases C <;> simp [SymValCtx.plug] at hvr
      | borrowShr _ _ => simp [AbsProjEntry.loanVal?] at hvr; rw [hpl] at hvr; cases C <;> simp [SymValCtx.plug] at hvr
      | _ => simp [AbsProjEntry.loanVal?] at hvr
  rcases hcoh.symCoherent σ τ hmem with ⟨H, hres, a_hi, a_l1, hb, hev, hrel⟩ | ⟨el, _, _, _, _, _, _, rfl, _⟩
  · exact ⟨H, hres, a_hi, a_l1, hb, hev, hrel⟩
  · exact absurd rfl (hns el)

theorem ExpandSymAdtProp.of_symHole {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {h_u : SymHole} {σ : SymId} {τ : SymTy}
    (hlook : h_u.read? Ω = some (.sym σ τ)) (hns : ∀ el, τ ≠ .slice el) :
    ExpandSymAdtProp sc γt Ω env_exec (.symHole h_u) σ τ :=
  ExpandSymAdtProp.of_target hlook hns

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_containsSym_iff_exists_ty {σ : SymId} :
    ∀ (v : SymVal), v.hasNoSymB = true → (v.containsSym σ = true ↔ ∃ τ₀, symValContainsSymTy σ τ₀ v) := by
  intro v hnb; constructor
  · intro h; induction v using SymVal.ind with
    | sym _ τ => simp only [SymVal.containsSym, beq_iff_eq] at h; subst h; exact ⟨τ, .sym⟩
    | symB _ _ => simp [SymVal.hasNoSymB] at hnb
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      exact (ih (by simpa [SymVal.hasNoSymB] using hnb) (by simpa [SymVal.containsSym] using h)).imp fun _ hx =>
        by first | exact .box hx | exact .borrowMut hx | exact .loanShr hx
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      have hnb_f : ∀ f ∈ fs, f.hasNoSymB = true := fun f hf => by
        rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hnb
        cases hfc : f.hasNoSymB with | true => rfl | false => have := hnb ⟨f, hf⟩ (List.mem_attach _ _); simp [hfc] at this
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
      obtain ⟨f, hf, hcf⟩ := h; obtain ⟨τ₀, hτ⟩ := ih f hf (hnb_f f hf) hcf
      first | exact ⟨τ₀, .tuple hf hτ⟩ | exact ⟨τ₀, .variant hf hτ⟩ | exact ⟨τ₀, .array hf hτ⟩ | exact ⟨τ₀, .slice hf hτ⟩
    | _ => simp [SymVal.containsSym] at h
  · rintro ⟨_, h⟩; exact tgt_containsSymTy_containsSym h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eadt_symBInner_containsPlainSym_iff {σ : SymId} :
    ∀ s : SymBInnerSnap, s.containsPlainSym σ = true ↔ ∃ τ₀, s.ContainsPlainSymTy σ τ₀ := fun s => by
  constructor
  · intro h; induction s using SymBInnerSnap.ind with
    | none => simp [SymBInnerSnap.containsPlainSym.eq_def] at h
    | shr v_in _ sub hns _ _ ih =>
      rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_true] at h
      rcases h with hv | hs
      · obtain ⟨τ₀, hτ⟩ := (eadt_containsSym_iff_exists_ty v_in hns).mp hv
        exact ⟨τ₀, by dsimp only [SymBInnerSnap.ContainsPlainSymTy]; rw [SymBInnerContainsSymTy.eq_def]; exact Or.inl hτ⟩
      · obtain ⟨τ₀, hτ⟩ := ih hs
        exact ⟨τ₀, by dsimp only [SymBInnerSnap.ContainsPlainSymTy]; rw [SymBInnerContainsSymTy.eq_def]; exact Or.inr hτ⟩
    | fields ss ih =>
      rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_true] at h
      obtain ⟨⟨f, hf⟩, _, hcf⟩ := h; obtain ⟨τ₀, hτ⟩ := ih f hf hcf
      exact ⟨τ₀, by dsimp only [SymBInnerSnap.ContainsPlainSymTy]; rw [SymBInnerContainsSymTy.eq_def]; exact ⟨f, hf, hτ⟩⟩
  · rintro ⟨_, h⟩; exact SymBInnerSnap.containsPlainSym_of_ContainsPlainSymTy h

/-- 0-step double evacuation for ADT/Tuple/Box expansions: alpha-evacuates all retired plain
    `.sym s` (`s ∈ σs`) inside `wit.Γ_symB` entries (`CharonStateInterpBody_evacuateFreshSyms`) and
    then clears `σs` from `wit.complSyms` and `wit.Γ_symB` keys (`CharonStateInterpBody_evacuateAndClearSymBList`),
    eliminating Conjunct 4 from `ReorgExpandAdtReady` cleanly (`[P1-B96-RSEA-6]`). -/
theorem CharonStateInterpBody_evacuateForExpand
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit0 : CharonStateWit sc γt Ω env_exec)
    {σs : List SymId} (hfresh : ∀ s ∈ σs, Ω.SymFresh s)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit0 extPin ⊢@{IProp GF}
      ∃ wit : CharonStateWit sc γt Ω env_exec,
        ⌜(∀ s ∈ σs, s ∉ wit.complSyms ∧ wit.Γ_symB.get? s = none) ∧
          (∀ s₀ e₀, (Ω.containsSymB s₀ ∨ s₀ ∈ wit.complSyms) → wit.Γ_symB.get? s₀ = some e₀ →
            ∀ s ∈ σs, e₀.valSym.containsSym s = false ∧ e₀.inner.containsPlainSym s = false)⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  refine (CharonStateInterpBody_evacuateFreshSyms sc γt γf fr Ω env_exec wit0 hfresh extPin).trans ?_
  iintro ⟨%wit1, %⟨hfr1, _⟩, Hbody1⟩
  icases (CharonStateInterpBody_evacuateAndClearSymBList sc γt γf fr Ω env_exec wit1 hfresh extPin) $$ Hbody1 with
    ⟨%wit, %⟨hnot, _, _, hback, _⟩, Hbody⟩
  iexists wit; isplitr
  · ipureintro; refine ⟨hnot, fun s₀ e₀ hc hg s hs => ?_⟩
    obtain ⟨s₁, _, hg1⟩ := hback s₀ e₀ hc hg
    have h1 := hfr1 s₁ e₀ hg1 s hs
    exact ⟨h1.1, Bool.eq_false_iff.mpr fun ht => by
      obtain ⟨τ₀, hτ⟩ := (eadt_symBInner_containsPlainSym_iff e₀.inner).mp ht
      exact h1.2 τ₀ hτ⟩
  · iexact Hbody

/-- Phase-2 target-readiness bundle for all 6 `ReorgOneWithEnv` ADT/Tuple/Box constructors (`shrReqsNil`). -/
noncomputable def ReorgExpandAdtReady (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (t : SymLoanTarget) (w : SymVal) (_σs : List SymId) : Prop :=
  t.insideLoanShr = false ∧
  AbsTargetPointeePreserved Ω t w ∧
  (∀ aid idx C, t = .absHole aid idx C → ∀ (wit : CharonStateWit sc γt Ω env_exec) (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry),
    (∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs) → (∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs) →
    ∀ Ω₁, t.replaceWithVal? Ω w = some Ω₁ →
    MutLoanSlotTyCoherent sc.env wit.L wit.U Ω →
    MutLoanSlotTyCoherent sc.env wit.L wit.U { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } })

theorem ReorgExpandAdtReady.of_symHole {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {h_u : SymHole} {w : SymVal} {σs : List SymId}
    (hns : h_u.insideLoanShr = false) :
    ReorgExpandAdtReady sc γt Ω env_exec (.symHole h_u) w σs :=
  ⟨hns, AbsTargetPointeePreserved.of_symHole Ω h_u w, fun _ _ _ h => by cases h⟩

/-- Phase-2 `.symB` entry + prePack readiness for `expandSymB{Box,Tuple,Struct}`. -/
noncomputable def ExpandSymBAdtProp (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx) (_t : SymLoanTarget) (σ : SymId) (ty_old : SymTy)
    (var? : Option (VariantId × Int)) (subTys : List SymTy) (σs : List SymId) : Prop :=
  ∀ wit : CharonStateWit sc γt Ω env_exec,
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
    (∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier ty_old) (heq : sc.ctx.carrier e.origTy = sc.ctx.carrier ty_old),
      wit.Γ_symB.get? σ = some e ∧ env_exec.vals σ ty_old = some a_l1 ∧
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB e.valSym e.origTy (cast heq.symm a_l1)) ∧
    SymBExpandEntryReady sc.env Ω wit.Γ_symB σ ty_old var? subTys ∧
    match ty_old with
    | .box innerTy =>
        (∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
          (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans) ∧ (∀ r ∈ e.regions, innerTy.containsRegion r = true)) ∧
        (∀ A ∈ Ω₁.abs, ∀ bt R r, .projLoans σ (.box bt) R ∈ A.entries → r ∈ R →
          (SymTy.box bt).giveBackSlotTy? [r] = innerTy.giveBackSlotTy? [r])
    | .tuple elemTys =>
        subTys = elemTys ∧
        (∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true → ∃ ts' R, e = .projLoans σ (.tuple ts') R) ∧
        (∀ A ∈ Ω₁.abs, ∀ ts' R r, .projLoans σ (.tuple ts') R ∈ A.entries → r ∈ R →
          (SymTy.tuple ts').giveBackSlotTy? [r] = (SymTy.tuple elemTys).giveBackSlotTy? [r]) ∧
        (∀ a_tup : sc.ctx.carrier (.tuple subTys), env_exec.vals σ (.tuple subTys) = some a_tup →
          ExpandAdtTupleSlotRes sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U Ω₁.abs σ σs subTys (cast (sc.ctx.carrier_tuple subTys) a_tup))
    | .adt id rs ts cs trs =>
        (∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true → ∃ id' rs' ts' cs' trs' R, e = .projLoans σ (.adt id' rs' ts' cs' trs') R) ∧
        (∀ a_adt : sc.ctx.carrier (.adt id rs ts cs trs), env_exec.vals σ (.adt id rs ts cs trs) = some a_adt →
          ∃ origTup, (match var? with
            | none => sc.ctx.adtCodec.unpackStruct? id rs ts cs trs subTys a_adt = some origTup ∧
                ExpandAdtPrePackAdtReady sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U Ω₁.abs σ id rs ts cs trs none subTys origTup σs
            | some (vid, _) => ∃ disc', sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt = some (vid, disc', ⟨subTys, origTup⟩) ∧
                ExpandAdtPrePackAdtReady sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U Ω₁.abs σ id rs ts cs trs (some vid) subTys origTup σs))
    | _ => True

theorem CharonStateInterpBody_peek_pure
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω ∧
        SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
          Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans ∧
        ProjSlotTyCoherent Ω ∧
        AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
        (∀ aid, Ω.AbsIdFresh aid → env_exec.backs aid = fun _ => pure (SlotValMap.empty sc.ctx))⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
  isplitr; · ipureintro; exact ⟨hwf, hcoh, hcoh_d, hpin_all, hfr_d⟩
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact ⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hextPin⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · iexact Hloc
  isplitl [Han]; · iexact Han
  isplitl [Hpoly]; · iexact Hpoly
  isplitl [HanonMut]; · iexact HanonMut
  isplitr; · iexact Hbdp
  isplitl [HdagL]; · isplitr; · { ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩ }; iexact HdagL
  iframe HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret

theorem sym_bind_same_of_ownVal {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {F : BorShrFracMap} {σ : SymId} {τ₁ τ₂ : SymTy} {H₁ : HiTyRel T GF Eff pc} {a₁ : H₁.HiTy}
    {v_llbc : LLBCVal} (hres₁ : env.resolve? τ₁ = some H₁) (hb₁ : Γ.Binds σ H₁ a₁) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ τ₁) τ₂ v_llbc ⊢@{IProp GF}
      ⌜env.resolve? τ₂ = some H₁⌝ ∗ OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ τ₁) τ₁ v_llbc := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
  cases hres₂ : env.resolve? τ₂ with
  | none => iintro %hf; cases hf
  | some H₂ =>
    iintro ⟨%a₂, %hb₂, Hown⟩
    rcases hb₁ with ⟨b₁, hg₁, rfl, rfl⟩
    rcases hb₂ with ⟨b₂, hg₂, hH₂, rfl⟩
    rw [hg₁] at hg₂; cases hg₂; cases hH₂
    isplitr; · { ipureintro; rfl }
    have h_eq := (OwnValLoanFrac_sym_iff env L Γ Γ_symB S γt F σ τ₁ τ₁ v_llbc b₁.val hres₁ ⟨b₁, hg₁, rfl, rfl⟩).2
    unfold OwnValLoanFrac at h_eq; iapply h_eq; iexact Hown

theorem sym_fresh_singleton_elim {Ω : SymState} {σ' : SymId} (hfresh : Ω.SymFresh σ') :
    ∀ s ∈ [σ'], Ω.SymFresh s := fun s hs => by simp only [List.mem_singleton] at hs; exact hs ▸ hfresh

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_map_attach_eraseAllRegions_eq (xs : List SymTy) :
    (xs.attach.map fun ⟨e, _⟩ => e.substRegion fun _ => .erased) = xs.map SymTy.eraseAllRegions := by
  induction xs with | nil => rfl | cons x xs ih => simp [List.attach_cons, SymTy.eraseAllRegions]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_map_attach_eraseAllRegions_tr_eq (xs : List SymTraitRef) :
    (xs.attach.map fun ⟨e, _⟩ => e.substRegion fun _ => .erased) = xs.map (SymTraitRef.substRegion fun _ => .erased) := by
  induction xs with | nil => rfl | cons x xs ih => simp [List.attach_cons]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_eqUpToErasedRegions_symm {τ₁ τ₂ : SymTy} (h : τ₁.eqUpToErasedRegions τ₂ = true) :
    τ₂.eqUpToErasedRegions τ₁ = true :=
  (eqUpToErasedRegions_iff τ₂ τ₁).mpr ((eqUpToErasedRegions_iff τ₁ τ₂).mp h).symm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_eqUpToErasedRegions_box_right {t₁ i₂ : SymTy}
    (h : t₁.eqUpToErasedRegions (.box i₂) = true) :
    ∃ i₁, t₁ = .box i₁ ∧ i₁.eqUpToErasedRegions i₂ = true := by
  have heq := (eqUpToErasedRegions_iff t₁ (.box i₂)).mp h
  rw [EqUpToRegions, SymTy.eraseAllRegions, SymTy.eraseAllRegions] at heq
  conv at heq => rhs; rw [SymTy.substRegion.eq_def]
  cases t₁ with
  | box i₁ =>
    conv at heq => lhs; rw [SymTy.substRegion.eq_def]
    simp only [SymTy.box.injEq] at heq
    exact ⟨i₁, rfl, (eqUpToErasedRegions_iff i₁ i₂).mpr heq⟩
  | _ =>
    (conv at heq => lhs; rw [SymTy.substRegion.eq_def])
    dsimp only at heq; cases heq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_eqUpToErasedRegions_tuple_right {t₁ : SymTy} {ts₂ : List SymTy}
    (h : t₁.eqUpToErasedRegions (.tuple ts₂) = true) :
    ∃ ts₁, t₁ = .tuple ts₁ ∧ ts₁.length = ts₂.length ∧
      ∀ i (h1 : i < ts₁.length) (h2 : i < ts₂.length), ts₁[i].eqUpToErasedRegions ts₂[i] = true := by
  have heq := (eqUpToErasedRegions_iff t₁ (.tuple ts₂)).mp h
  rw [EqUpToRegions, SymTy.eraseAllRegions, SymTy.eraseAllRegions] at heq
  conv at heq => rhs; rw [SymTy.substRegion.eq_def]
  cases t₁ with
  | tuple ts₁ =>
    conv at heq => lhs; rw [SymTy.substRegion.eq_def]
    simp only [eadt_map_attach_eraseAllRegions_eq, SymTy.tuple.injEq] at heq
    have hlen : ts₁.length = ts₂.length := by have := congrArg List.length heq; simpa using this
    refine ⟨ts₁, rfl, hlen, fun i h1 h2 => ?_⟩
    have gi := congrArg (·[i]?) heq
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at gi
    exact (eqUpToErasedRegions_iff ts₁[i] ts₂[i]).mpr gi
  | _ =>
    (conv at heq => lhs; rw [SymTy.substRegion.eq_def])
    dsimp only at heq; cases heq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_eqUpToErasedRegions_adt_right {t₁ : SymTy} {id : TypeDeclId}
    {rs₂ : List RegionVar} {ts₂ : List SymTy} {cs : List Int} {trs₂ : List SymTraitRef}
    (h : t₁.eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true) :
    ∃ rs₁ ts₁ trs₁, t₁ = .adt id rs₁ ts₁ cs trs₁ ∧
      (SymTy.adt id rs₁ ts₁ cs trs₁).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true := by
  have heq := (eqUpToErasedRegions_iff t₁ (.adt id rs₂ ts₂ cs trs₂)).mp h
  rw [EqUpToRegions, SymTy.eraseAllRegions, SymTy.eraseAllRegions] at heq
  conv at heq => rhs; rw [SymTy.substRegion.eq_def]
  cases t₁ with
  | adt id₁ rs₁ ts₁ cs₁ trs₁ =>
    conv at heq => lhs; rw [SymTy.substRegion.eq_def]
    simp only [eadt_map_attach_eraseAllRegions_eq, eadt_map_attach_eraseAllRegions_tr_eq, SymTy.adt.injEq] at heq
    rcases heq with ⟨rfl, _, _, rfl, _⟩; exact ⟨rs₁, ts₁, trs₁, rfl, h⟩
  | _ =>
    (conv at heq => lhs; rw [SymTy.substRegion.eq_def])
    dsimp only at heq; cases heq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_eqUpToErasedRegions_box_inv {innerTy τ₂ : SymTy}
    (h : (SymTy.box innerTy).eqUpToErasedRegions τ₂ = true) :
    ∃ innerTy₂, τ₂ = .box innerTy₂ ∧ innerTy.eqUpToErasedRegions innerTy₂ = true := by
  obtain ⟨i₁, rfl, h1⟩ := eadt_eqUpToErasedRegions_box_right (eadt_eqUpToErasedRegions_symm h)
  exact ⟨i₁, rfl, eadt_eqUpToErasedRegions_symm h1⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_eqUpToErasedRegions_tuple_inv {elemTys : List SymTy} {τ₂ : SymTy}
    (h : (SymTy.tuple elemTys).eqUpToErasedRegions τ₂ = true) :
    ∃ elemTys₂, τ₂ = .tuple elemTys₂ ∧ elemTys.length = elemTys₂.length ∧
      ∀ i (h1 : i < elemTys.length) (h2 : i < elemTys₂.length), elemTys[i].eqUpToErasedRegions elemTys₂[i] = true := by
  obtain ⟨elemTys₂, rfl, hlen, hpt⟩ := eadt_eqUpToErasedRegions_tuple_right (eadt_eqUpToErasedRegions_symm h)
  exact ⟨elemTys₂, rfl, hlen.symm, fun i h1 h2 => eadt_eqUpToErasedRegions_symm (hpt i h2 h1)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_eqUpToErasedRegions_adt_inv {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
    {cs : List Int} {trs : List SymTraitRef} {τ₂ : SymTy}
    (h : (SymTy.adt id rs ts cs trs).eqUpToErasedRegions τ₂ = true) :
    ∃ rs₂ ts₂ trs₂, τ₂ = .adt id rs₂ ts₂ cs trs₂ ∧
      (SymTy.adt id rs ts cs trs).eqUpToErasedRegions (.adt id rs₂ ts₂ cs trs₂) = true := by
  obtain ⟨rs₂, ts₂, trs₂, rfl, _⟩ := eadt_eqUpToErasedRegions_adt_right (eadt_eqUpToErasedRegions_symm h)
  exact ⟨rs₂, ts₂, trs₂, rfl, h⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_heq_prod_mk {α₁ α₂ β₁ β₂ : Type} {x₁ : α₁} {x₂ : α₂} {y₁ : β₁} {y₂ : β₂}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (hx : HEq x₂ x₁) (hy : HEq y₂ y₁) :
    HEq (x₂, y₂) (x₁, y₁) := by
  subst hα hβ; cases hx; cases hy; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_map_carrier_eq_of_pointwise {ctx : PolyTyCtx Eff krate fd} :
    ∀ {τs₁ τs₂ : List SymTy}, τs₁.length = τs₂.length →
      (∀ i (h1 : i < τs₁.length) (h2 : i < τs₂.length), ctx.carrier τs₁[i] = ctx.carrier τs₂[i]) →
      τs₁.map ctx.carrier = τs₂.map ctx.carrier
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, hlen, hpt => by
    simp only [List.map_cons]
    have h0 := hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    rw [List.getElem_cons_zero, List.getElem_cons_zero] at h0
    rw [h0, eadt_map_carrier_eq_of_pointwise (Nat.succ.inj hlen) fun i h1 h2 => hpt (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by cases h

/-- Pure list relation stating `vals` binds each `(σᵢ, tyᵢ)` to the corresponding field carrier of `tup`. -/
def EnvBindsRightProd {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (vals : SymValEnv ctx) : (σs : List SymId) → (tys : List SymTy) → rightProdType (tys.map ctx.carrier) → Prop
  | [], [], _ => True
  | [s], [ty], a => vals s ty = some a
  | s₁ :: s₂ :: ss, ty₁ :: ty₂ :: ts, (a₁, a_tl) =>
    vals s₁ ty₁ = some a₁ ∧ EnvBindsRightProd vals (s₂ :: ss) (ty₂ :: ts) a_tl
  | _, _, _ => False

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_evalSymValTuple_heq_erased {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals : SymValEnv ctx} :
    ∀ {σs : List SymId} {τs₁ τs₂ : List SymTy} {tup₁ : rightProdType (τs₁.map ctx.carrier)},
      σs.length = τs₁.length → τs₁.length = τs₂.length →
      EnvBindsRightProd vals σs τs₁ tup₁ →
      (∀ i (h1 : i < τs₁.length) (h2 : i < τs₂.length),
        τs₁[i].eqUpToErasedRegions τs₂[i] = true ∧ ctx.carrier τs₁[i] = ctx.carrier τs₂[i]) →
      ∃ tup₂ : rightProdType (τs₂.map ctx.carrier),
        HEq tup₂ tup₁ ∧
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω vals
          ((σs.zip τs₁).map fun (σ', ty) => SymVal.mkSym σ' ty) τs₂ tup₂ := by
  intro σs τs₁ τs₂ tup₁ hlen1 hlen2 hbind hpt
  cases σs with
  | nil =>
    cases τs₁ with | cons _ _ => simp at hlen1 | nil => cases τs₂ with | cons _ _ => simp at hlen2 | nil =>
      exact ⟨(), by cases tup₁; exact HEq.rfl, .nil⟩
  | cons σ₁ ss =>
    cases τs₁ with | nil => simp at hlen1 | cons ty₁ ts₁ => cases τs₂ with | nil => simp at hlen2 | cons ty₂ ts₂ =>
      cases ss with
      | nil =>
        cases ts₁ with | cons _ _ => simp at hlen1 | nil => cases ts₂ with | cons _ _ => simp at hlen2 | nil =>
          obtain ⟨heqTy, hcar⟩ := hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          have hget : vals σ₁ ty₁ = some tup₁ := hbind
          refine ⟨cast hcar tup₁, cast_heq hcar tup₁, ?_⟩
          simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
          cases hb : ty₁.hasBorrows with
          | false => simp only [SymVal.mkSym, hb, Bool.false_eq_true, ↓reduceIte]; exact .single (.sym hget heqTy hcar)
          | true => simp only [SymVal.mkSym, hb, ↓reduceIte]; exact .single (.symB hget heqTy hcar)
      | cons σ₂ sss =>
        cases ts₁ with | nil => simp at hlen1 | cons ty₁' ts₁' => cases ts₂ with | nil => simp at hlen2 | cons ty₂' ts₂' =>
          obtain ⟨heqTy₁, hcar₁⟩ := hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          have hget₁ : vals σ₁ ty₁ = some tup₁.1 := hbind.1
          obtain ⟨tl₂, hheq_tl, htl_ev⟩ := eadt_evalSymValTuple_heq_erased
            (σs := σ₂ :: sss) (τs₁ := ty₁' :: ts₁') (τs₂ := ty₂' :: ts₂') (tup₁ := tup₁.2)
            (Nat.succ.inj hlen1) (Nat.succ.inj hlen2) hbind.2 fun i h1 h2 => hpt (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
          have hmap_tl : (ty₁' :: ts₁').map ctx.carrier = (ty₂' :: ts₂').map ctx.carrier :=
            eadt_map_carrier_eq_of_pointwise (Nat.succ.inj hlen2) fun i h1 h2 => (hpt (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)).2
          refine ⟨(cast hcar₁ tup₁.1, tl₂), eadt_heq_prod_mk hcar₁ (congrArg rightProdType hmap_tl) (cast_heq hcar₁ tup₁.1) hheq_tl, ?_⟩
          simp only [List.zip_cons_cons, List.map_cons]
          cases hb : ty₁.hasBorrows with
          | false => simp only [SymVal.mkSym, hb, Bool.false_eq_true, ↓reduceIte]; exact .cons (.sym hget₁ heqTy₁ hcar₁) htl_ev
          | true => simp only [SymVal.mkSym, hb, ↓reduceIte]; exact .cons (.symB hget₁ heqTy₁ hcar₁) htl_ev

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem evalSymVal_symOrSymB_box_hole {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {vals₁ vals₂ : SymValEnv ctx}
    {σ σ' : SymId} {innerTy : SymTy} {v_old : SymVal}
    (hv_old : v_old = .sym σ (.box innerTy) ∨ v_old = .symB σ (.box innerTy))
    {a_box : ctx.carrier (.box innerTy)}
    (hget_old : vals₁ σ (.box innerTy) = some a_box)
    (hget_new : vals₂ σ' innerTy = some (cast (ctx.carrier_box innerTy) a_box)) :
    ∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals₁ v_old τ_sub a_sub →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' vals₂ (.box (SymVal.mkSym σ' innerTy)) τ_sub a_sub := by
  have h_nonpat : ∀ (τ_sub : SymTy), (∀ b p, τ_sub ≠ .pattern b p) → ∀ (a_sub : ctx.carrier τ_sub),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals₁ v_old τ_sub a_sub →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' vals₂ (.box (SymVal.mkSym σ' innerTy)) τ_sub a_sub := by
    intro τ_sub hnp a_sub hev
    have hcases : ∃ (heqTy : (SymTy.box innerTy).eqUpToErasedRegions τ_sub = true)
        (heq : ctx.carrier (.box innerTy) = ctx.carrier τ_sub), a_sub = cast heq a_box := by
      rcases hv_old with rfl | rfl
      · cases hev with
        | sym h1 h2 h3 => rw [hget_old] at h1; injection h1 with heq_a; subst heq_a; exact ⟨h2, h3, rfl⟩
        | pattern => exact absurd rfl (hnp _ _)
      · cases hev with
        | symB h1 h2 h3 => rw [hget_old] at h1; injection h1 with heq_a; subst heq_a; exact ⟨h2, h3, rfl⟩
        | pattern => exact absurd rfl (hnp _ _)
    obtain ⟨heqTy, heq, rfl⟩ := hcases
    obtain ⟨innerTy₂, rfl, heq_in⟩ := eadt_eqUpToErasedRegions_box_inv heqTy
    have hcar_in : ctx.carrier innerTy = ctx.carrier innerTy₂ := by rw [← ctx.carrier_box innerTy, ← ctx.carrier_box innerTy₂]; exact heq
    have hev_in : EvalSymVal krate opaqueAdts ctx sglobSig Ω' vals₂ (SymVal.mkSym σ' innerTy) innerTy₂
        (cast hcar_in (cast (ctx.carrier_box innerTy) a_box)) := by
      cases hb : innerTy.hasBorrows with
      | false => simp only [SymVal.mkSym, hb, Bool.false_eq_true, ↓reduceIte]; exact .sym hget_new heq_in hcar_in
      | true => simp only [SymVal.mkSym, hb, ↓reduceIte]; exact .symB hget_new heq_in hcar_in
    have hcast_eq : cast (ctx.carrier_box innerTy₂).symm (cast hcar_in (cast (ctx.carrier_box innerTy) a_box)) = cast heq a_box := by
      apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
    rw [← hcast_eq]; exact .box hev_in
  intro τ_sub; induction τ_sub with
  | pattern base pat ih =>
    intro a_sub hev
    rcases hv_old with rfl | rfl
    · cases hev with
      | sym _ h2 _ =>
        have h_eq := (eqUpToErasedRegions_iff (.box innerTy) (.pattern base pat)).mp h2
        rw [EqUpToRegions, SymTy.eraseAllRegions, SymTy.eraseAllRegions] at h_eq
        conv at h_eq => lhs; rw [SymTy.substRegion.eq_def]
        conv at h_eq => rhs; rw [SymTy.substRegion.eq_def]
        cases h_eq
      | pattern hb he => exact .pattern (ih _ hb) he
    · cases hev with
      | symB _ h2 _ =>
        have h_eq := (eqUpToErasedRegions_iff (.box innerTy) (.pattern base pat)).mp h2
        rw [EqUpToRegions, SymTy.eraseAllRegions, SymTy.eraseAllRegions] at h_eq
        conv at h_eq => lhs; rw [SymTy.substRegion.eq_def]
        conv at h_eq => rhs; rw [SymTy.substRegion.eq_def]
        cases h_eq
      | pattern hb he => exact .pattern (ih _ hb) he
  | _ => intro a_sub hev; refine h_nonpat _ ?_ a_sub hev; intro _ _ h; cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem evalSymVal_symOrSymB_tuple_hole {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {vals₁ vals₂ : SymValEnv ctx}
    {σ : SymId} {elemTys : List SymTy} {σs : List SymId} {v_old : SymVal}
    (hv_old : v_old = .sym σ (.tuple elemTys) ∨ v_old = .symB σ (.tuple elemTys))
    (hlen : σs.length = elemTys.length)
    {a_tup : ctx.carrier (.tuple elemTys)}
    (hget_old : vals₁ σ (.tuple elemTys) = some a_tup)
    (hbind : EnvBindsRightProd vals₂ σs elemTys (cast (ctx.carrier_tuple elemTys) a_tup)) :
    ∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals₁ v_old τ_sub a_sub →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' vals₂
        (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) τ_sub a_sub := by
  have h_nonpat : ∀ (τ_sub : SymTy), (∀ b p, τ_sub ≠ .pattern b p) → ∀ (a_sub : ctx.carrier τ_sub),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals₁ v_old τ_sub a_sub →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' vals₂
        (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) τ_sub a_sub := by
    intro τ_sub hnp a_sub hev
    have hcases : ∃ (heqTy : (SymTy.tuple elemTys).eqUpToErasedRegions τ_sub = true)
        (heq : ctx.carrier (.tuple elemTys) = ctx.carrier τ_sub), a_sub = cast heq a_tup := by
      rcases hv_old with rfl | rfl
      · cases hev with
        | sym h1 h2 h3 => rw [hget_old] at h1; injection h1 with heq_a; subst heq_a; exact ⟨h2, h3, rfl⟩
        | pattern => exact absurd rfl (hnp _ _)
      · cases hev with
        | symB h1 h2 h3 => rw [hget_old] at h1; injection h1 with heq_a; subst heq_a; exact ⟨h2, h3, rfl⟩
        | pattern => exact absurd rfl (hnp _ _)
    obtain ⟨heqTy, heq, rfl⟩ := hcases
    obtain ⟨elemTys₂, rfl, hlen2, hpt⟩ := eadt_eqUpToErasedRegions_tuple_inv heqTy
    obtain ⟨tup₂, hheq_tup, hev_tup⟩ := eadt_evalSymValTuple_heq_erased hlen hlen2 hbind fun i h1 h2 =>
      ⟨hpt i h1 h2, ctx.carrier_eq_of_eraseSlotTy_eq (symTy_eraseSlotTy_of_eqUpToErasedRegions (hpt i h1 h2))⟩
    have hcast_eq : cast heq a_tup = cast (ctx.carrier_tuple elemTys₂).symm tup₂ := by
      apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (hheq_tup.symm.trans (cast_heq _ _).symm))
    exact .tuple hev_tup (ctx.carrier_tuple elemTys₂) hcast_eq
  intro τ_sub; induction τ_sub with
  | pattern base pat ih =>
    intro a_sub hev
    rcases hv_old with rfl | rfl
    · cases hev with
      | sym _ h2 _ =>
        have h_eq := (eqUpToErasedRegions_iff (.tuple elemTys) (.pattern base pat)).mp h2
        rw [EqUpToRegions, SymTy.eraseAllRegions, SymTy.eraseAllRegions] at h_eq
        conv at h_eq => lhs; rw [SymTy.substRegion.eq_def]
        conv at h_eq => rhs; rw [SymTy.substRegion.eq_def]
        cases h_eq
      | pattern hb he => exact .pattern (ih _ hb) he
    · cases hev with
      | symB _ h2 _ =>
        have h_eq := (eqUpToErasedRegions_iff (.tuple elemTys) (.pattern base pat)).mp h2
        rw [EqUpToRegions, SymTy.eraseAllRegions, SymTy.eraseAllRegions] at h_eq
        conv at h_eq => lhs; rw [SymTy.substRegion.eq_def]
        conv at h_eq => rhs; rw [SymTy.substRegion.eq_def]
        cases h_eq
      | pattern hb he => exact .pattern (ih _ hb) he
  | _ => intro a_sub hev; refine h_nonpat _ ?_ a_sub hev; intro _ _ h; cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem evalSymVal_symOrSymB_adt_hole {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {vals₁ vals₂ : SymValEnv ctx}
    (hadt_erase : AdtCodecEraseCoh krate opaqueAdts ctx)
    {σ : SymId} {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {var? : Option (VariantId × Int)} {fieldTys : List SymTy} {σs : List SymId} {v_old : SymVal}
    (hv_old : v_old = .sym σ (.adt id rs ts cs trs) ∨ v_old = .symB σ (.adt id rs ts cs trs))
    (hadt : structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (var?, fieldTys))
    (hlen : σs.length = fieldTys.length)
    {a_adt : ctx.carrier (.adt id rs ts cs trs)}
    (hget_old : vals₁ σ (.adt id rs ts cs trs) = some a_adt)
    {tup : rightProdType (fieldTys.map ctx.carrier)}
    (hunp : match var? with
      | none => ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt = some tup
      | some (vid, _disc) => ∃ disc', ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt = some (vid, disc', ⟨fieldTys, tup⟩))
    (hbind : EnvBindsRightProd vals₂ σs fieldTys tup) :
    let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
    let w := match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs
    ∀ (τ_sub : SymTy) (a_sub : ctx.carrier τ_sub),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals₁ v_old τ_sub a_sub →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' vals₂ w τ_sub a_sub := by
  intro fs w
  have h_nonpat : ∀ (τ_sub : SymTy), (∀ b p, τ_sub ≠ .pattern b p) → ∀ (a_sub : ctx.carrier τ_sub),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals₁ v_old τ_sub a_sub →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' vals₂ w τ_sub a_sub := by
    intro τ_sub hnp a_sub hev
    have hcases : ∃ (heqTy : (SymTy.adt id rs ts cs trs).eqUpToErasedRegions τ_sub = true)
        (heq : ctx.carrier (.adt id rs ts cs trs) = ctx.carrier τ_sub), a_sub = cast heq a_adt := by
      rcases hv_old with rfl | rfl
      · cases hev with
        | sym h1 h2 h3 => rw [hget_old] at h1; injection h1 with heq_a; subst heq_a; exact ⟨h2, h3, rfl⟩
        | pattern => exact absurd rfl (hnp _ _)
      · cases hev with
        | symB h1 h2 h3 => rw [hget_old] at h1; injection h1 with heq_a; subst heq_a; exact ⟨h2, h3, rfl⟩
        | pattern => exact absurd rfl (hnp _ _)
    obtain ⟨heqTy, heq, rfl⟩ := hcases
    obtain ⟨rs₂, ts₂, trs₂, rfl, heq_adt⟩ := eadt_eqUpToErasedRegions_adt_inv heqTy
    cases var? with
    | none =>
      have hunp0 : ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt = some tup := hunp
      obtain ⟨fieldTys₂, hadt₂, hlen2, hpt⟩ := expandAdt_struct_fields_erase ctx id rs ts cs trs rs₂ ts₂ trs₂ fieldTys heq_adt hadt
      obtain ⟨tup₂, hheq_tup, hev_tup⟩ := eadt_evalSymValTuple_heq_erased hlen hlen2 hbind hpt
      have hpack := hadt_erase.packStruct_erase id rs ts cs trs rs₂ ts₂ trs₂ fieldTys fieldTys₂ tup a_adt heq_adt hadt hadt₂ hunp0 heq tup₂ hheq_tup
      exact .structAdt hadt₂ hev_tup hpack
    | some p =>
      rcases p with ⟨vid, disc⟩
      obtain ⟨vd, hvd⟩ := structAdtFields?_to_enumAdtVariantFields? hadt
      obtain ⟨disc', hunp0⟩ := hunp
      obtain ⟨fieldTys₂, hvd₂, hlen2, hpt⟩ := expandAdt_enum_fields_erase ctx id rs ts cs trs rs₂ ts₂ trs₂ vid disc vd fieldTys heq_adt hvd
      obtain ⟨tup₂, hheq_tup, hev_tup⟩ := eadt_evalSymValTuple_heq_erased hlen hlen2 hbind hpt
      have hpack := hadt_erase.packVariant_erase id rs ts cs trs rs₂ ts₂ trs₂ vid disc disc' vd vd fieldTys fieldTys₂ tup a_adt heq_adt hvd hvd₂ hunp0 heq tup₂ hheq_tup
      exact .enumAdt hvd₂ hev_tup hpack
  intro τ_sub; induction τ_sub with
  | pattern base pat ih =>
    intro a_sub hev
    rcases hv_old with rfl | rfl
    · cases hev with
      | sym _ h2 _ =>
        have h_eq := (eqUpToErasedRegions_iff (.adt id rs ts cs trs) (.pattern base pat)).mp h2
        rw [EqUpToRegions, SymTy.eraseAllRegions, SymTy.eraseAllRegions] at h_eq
        conv at h_eq => lhs; rw [SymTy.substRegion.eq_def]
        conv at h_eq => rhs; rw [SymTy.substRegion.eq_def]
        cases h_eq
      | pattern hb he => exact .pattern (ih _ hb) he
    · cases hev with
      | symB _ h2 _ =>
        have h_eq := (eqUpToErasedRegions_iff (.adt id rs ts cs trs) (.pattern base pat)).mp h2
        rw [EqUpToRegions, SymTy.eraseAllRegions, SymTy.eraseAllRegions] at h_eq
        conv at h_eq => lhs; rw [SymTy.substRegion.eq_def]
        conv at h_eq => rhs; rw [SymTy.substRegion.eq_def]
        cases h_eq
      | pattern hb he => exact .pattern (ih _ hb) he
  | _ => intro a_sub hev; refine h_nonpat _ ?_ a_sub hev; intro _ _ h; cases h

theorem eadt_symBindingCoherent_congr {ctx : PolyTyCtx Eff krate fd}
    {env : HiTypeEnv T GF Eff pc} {bridge : HiCarrierBridge env ctx}
    {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc} {vals₁ vals₂ : SymValEnv ctx} {s : SymId} {τ₀ : SymTy}
    (hΓ : Γ₂.get? s = Γ₁.get? s) (hv : ∀ τ, vals₂ s τ = vals₁ s τ)
    (h : SymBindingCoherent env ctx bridge Γ₁ vals₁ s τ₀) :
    SymBindingCoherent env ctx bridge Γ₂ vals₂ s τ₀ := by
  have hbg : ∀ {H : HiTyRel T GF Eff pc} {a : H.HiTy}, Γ₁.Binds s H a → Γ₂.Binds s H a :=
    fun ⟨b, hg, hH, hval⟩ => ⟨b, hΓ.trans hg, hH, hval⟩
  rcases h with ⟨H, hr, ah, al, hb, h1, hrel⟩ | ⟨el, len, H, hr, ah, asl, aar, rfl, hb, hsl, harr, hl, hc, hrel⟩
  · exact Or.inl ⟨H, hr, ah, al, hbg hb, (hv τ₀).trans h1, hrel⟩
  · exact Or.inr ⟨el, len, H, hr, ah, asl, aar, rfl, hbg hb, (hv (.slice el)).trans hsl, (hv (.array el len)).trans harr, hl, hc, hrel⟩

theorem eadt_ownSymBInnerList_replicate_none (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (fs : List SymVal) (τs : List SymTy), fs.length = τs.length →
      iprop(emp) ⊢@{IProp GF} OwnSymBInnerList env L Γ Γ_symB S γt (List.replicate τs.length .none) fs τs
  | [], [], _ => (OwnSymBInnerList_nil_iff env L Γ Γ_symB S γt).2
  | f :: fs, t :: ts, hl => by
    simp only [List.length_cons, List.replicate_succ]
    iintro _
    iapply (OwnSymBInnerList_cons_iff env L Γ Γ_symB S γt .none (List.replicate ts.length .none) f fs t ts).2
    isplitl []
    · iapply (OwnSymBInner_none_iff env L Γ Γ_symB S γt f t).2; itrivial
    · iapply eadt_ownSymBInnerList_replicate_none env L Γ Γ_symB S γt fs ts (Nat.succ.inj hl); itrivial
  | [], _ :: _, h | _ :: _, [], h => by cases h

theorem eadt_ownSymBInnerList_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc} (γt : LLBCThreadId) :
    ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
      (∀ s ∈ ss, ∀ ℓ, s.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
      (∀ s ∈ ss, ∀ σ, s.containsPlainSym σ = true → Γ₁.get? σ = Γ₂.get? σ) →
      (∀ s ∈ ss, ∀ ℓ, (s.containsLoanShr ℓ = true ∨ s.containsBorrowShrRes ℓ = true) → S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) →
      OwnSymBInnerList env L₁ Γ₁ Γ_symB₁ S₁ γt ss fs τs ⊣⊢@{IProp GF} OwnSymBInnerList env L₂ Γ₂ Γ_symB₂ S₂ γt ss fs τs
  | [], [], [], _, _, _ =>
    (OwnSymBInnerList_nil_iff env L₁ Γ₁ Γ_symB₁ S₁ γt).trans (OwnSymBInnerList_nil_iff env L₂ Γ₂ Γ_symB₂ S₂ γt).symm
  | s :: ss, f :: fs, t :: ts, hL, hΓ, hS =>
    (OwnSymBInnerList_cons_iff env L₁ Γ₁ Γ_symB₁ S₁ γt s ss f fs t ts).trans
      (.trans (BI.sep_congr (OwnSymBInner_congr_ctx env γt s f t (hL s (.head _)) (hΓ s (.head _)) (hS s (.head _)))
          (eadt_ownSymBInnerList_congr_ctx env γt ss fs ts (fun g hg => hL g (.tail _ hg)) (fun g hg => hΓ g (.tail _ hg)) (fun g hg => hS g (.tail _ hg))))
        (OwnSymBInnerList_cons_iff env L₂ Γ₂ Γ_symB₂ S₂ γt s ss f fs t ts).symm)
  | [], _ :: _, _, _, _, _ | [], [], _ :: _, _, _, _ | _ :: _, [], _, _, _, _ | _ :: _, _ :: _, [], _, _, _ => by
    unfold OwnSymBInnerList; rw [ownSymBInnerListCore.eq_def, ownSymBInnerListCore.eq_def]; exact .rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_symBInnerCoherentList_replicate_none {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals : SymValEnv ctx} :
    ∀ (fs : List SymVal) (τs : List SymTy), fs.length = τs.length →
      SymBInnerCoherentList opaqueAdts ctx sglobSig Ω vals (List.replicate τs.length .none) fs τs
  | [], [], _ => by simp [SymBInnerCoherentList]
  | _ :: fs, _ :: ts, h => by
    simp only [List.length_cons, List.replicate_succ]
    rw [SymBInnerCoherentList.eq_def]; dsimp only; rw [SymBInnerCoherent.eq_def]
    exact ⟨trivial, eadt_symBInnerCoherentList_replicate_none fs ts (Nat.succ.inj h)⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_symBInnerCoherentList_getElem {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {vals : SymValEnv ctx} :
    ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy) (i : Nat)
      (h1 : i < ss.length) (h2 : i < fs.length) (h3 : i < τs.length),
      SymBInnerCoherentList opaqueAdts ctx sglobSig Ω vals ss fs τs →
      SymBInnerCoherent opaqueAdts ctx sglobSig Ω vals ss[i] fs[i] τs[i]
  | _ :: _, _ :: _, _ :: _, 0, _, _, _, h => by rw [SymBInnerCoherentList.eq_def] at h; exact h.1
  | _ :: ss, _ :: fs, _ :: ts, i + 1, h1, h2, h3, h => by
    rw [SymBInnerCoherentList.eq_def] at h
    exact eadt_symBInnerCoherentList_getElem ss fs ts i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) (Nat.lt_of_succ_lt_succ h3) h.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_symBInnerSnap_containsPlainSym_fields_mem {s₀ : SymBInnerSnap} {ss : List SymBInnerSnap}
    {σ : SymId} (hm : s₀ ∈ ss) (h : (SymBInnerSnap.fields ss).containsPlainSym σ = false) :
    s₀.containsPlainSym σ = false := by
  rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_false] at h
  exact Bool.eq_false_iff.mpr fun ht => h ⟨s₀, hm⟩ (List.mem_attach _ _) ht

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_symBInnerSnap_containsBorrowShrRes_fields_mem {s₀ : SymBInnerSnap} {ss : List SymBInnerSnap}
    {ℓ : LLBC.Loan} (hm : s₀ ∈ ss) (h : s₀.containsBorrowShrRes ℓ = true) :
    (SymBInnerSnap.fields ss).containsBorrowShrRes ℓ = true := by
  rw [SymBInnerSnap.containsBorrowShrRes.eq_def, List.any_eq_true]
  exact ⟨⟨s₀, hm⟩, List.mem_attach _ _, h⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_symB_list_inner_rel {e0 : SymBValEntry} {subTys : List SymTy} {σs : List SymId}
    (hinn : e0.inner = .none ∨ ∃ ss_in : List SymBInnerSnap, e0.inner = .fields ss_in ∧ ss_in.length = subTys.length ∧
      ∀ p ∈ ss_in.zip subTys, p.2.hasBorrows = false → p.1.isAllNone = true)
    (hfr : ∀ s ∈ σs, e0.inner.containsPlainSym s = false) :
    let ss_in := match e0.inner with | .fields ss => ss | _ => List.replicate subTys.length .none
    ((e0.inner = .none ∧ ss_in = List.replicate subTys.length .none) ∨ (e0.inner = .fields ss_in ∧ ss_in.length = subTys.length)) ∧
    (∀ p ∈ ss_in.zip subTys, p.2.hasBorrows = false → p.1.isAllNone = true) ∧
    (∀ s₀ ∈ ss_in, ∀ s ∈ σs, s₀.containsPlainSym s = false) := by
  intro ss_in; rcases hinn with hnone | ⟨ss, hfs, hlen_ss, hnb⟩
  · dsimp only [ss_in]; rw [hnone]; exact ⟨Or.inl ⟨rfl, rfl⟩,
      fun p hp _ => by have hnone' : p.1 = .none := (List.mem_replicate.mp (List.of_mem_zip hp).1).2; simp [hnone', SymBInnerSnap.isAllNone],
      fun s₀ hs₀ s _ => by simp only [List.mem_replicate] at hs₀; rw [hs₀.2, SymBInnerSnap.containsPlainSym.eq_def]⟩
  · dsimp only [ss_in]; rw [hfs]; exact ⟨Or.inr ⟨rfl, hlen_ss⟩, hnb, fun s₀ hs₀ s hm => eadt_symBInnerSnap_containsPlainSym_fields_mem hs₀ (hfs ▸ hfr s hm)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eadt_mem_zip_of_getElem? {α β : Type _} {xs : List α} {ys : List β} {i : Nat} {a : α} {b : β}
    (hx : xs[i]? = some a) (hy : ys[i]? = some b) : (a, b) ∈ xs.zip ys := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons x xs ih => cases ys with | nil => simp at hy | cons y ys => cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy; subst hx hy; exact .head _
    | succ j => exact .tail _ (ih hx hy)


/-! ## Section 4: `expand_focus_ctx_holeTy` -/

private theorem expand_focus_holeTy_pattern {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} {C : SymValCtx} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {γt : LLBCThreadId} {F : BorShrFracMap} {v_hole : SymVal} {base : SymTy} {pat : TypePattern} {v_llbc : LLBCVal}
    (hne : C ≠ .hole) (hne_shr : ∀ ℓ C', C ≠ .loanShr ℓ C')
    (hrec : OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) base v_llbc ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
        ⌜symValCtxHoleTy? env.krate C base = some τ_sub⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
          ⌜(∀ σ, σ ∈ symsInCtx C → Γ'.get? σ = Γ.get? σ) ∧
           (∀ σ, σ ∈ symBsInCtx C → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
           (∀ σ e, σ ∈ symBsInCtx C → Γ_symB.get? σ = some e →
             ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ C = true → S.ownsSnapFn (L ℓ) = false) ∧
           (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx C) v_hole' τ_sub v_sub -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt F (C.plug v_hole') base v_llbc)) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) (.pattern base pat) v_llbc ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
        ⌜symValCtxHoleTy? env.krate C (.pattern base pat) = some τ_sub⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
          ⌜(∀ σ, σ ∈ symsInCtx C → Γ'.get? σ = Γ.get? σ) ∧
           (∀ σ, σ ∈ symBsInCtx C → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
           (∀ σ e, σ ∈ symBsInCtx C → Γ_symB.get? σ = some e →
             ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ C = true → S.ownsSnapFn (L ℓ) = false) ∧
           (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx C) v_hole' τ_sub v_sub -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt F (C.plug v_hole') (.pattern base pat) v_llbc) := by
  have hnot := ovs_pattern_hnot_of_plug (C := C) (v_hole := v_hole) hne hne_shr
  refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat v_llbc hnot).1.trans (hrec.trans ?_)
  iintro ⟨%τ_sub, %v_sub, %hs, Hsub, Hwand⟩; iexists τ_sub, v_sub
  isplitr; · ipureintro; rw [symValCtxHoleTy?_pattern_of_ne_hole env.krate hne hne_shr]; exact hs
  isplitl [Hsub]; · iexact Hsub
  iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'
  have hnot' := ovs_pattern_hnot_of_plug (C := C) (v_hole := v_hole') hne hne_shr
  iapply (OwnValLoanFrac_pattern_iff env L Γ' Γ_symB' S γt F (C.plug v_hole') base pat v_llbc hnot').2
  iapply Hwand $$ %Γ' %Γ_symB' %v_hole' [] Hsub'; ipureintro; exact hctx

private theorem expand_focus_holeTy_list_wrap {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {γt : LLBCThreadId} {F : BorShrFracMap} (C_wrap : SymValCtx)
    (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal) (v_hole : SymVal)
    (τs : List SymTy) (vs : List LLBCVal) (τ_all : SymTy) (v_llbc_all : LLBCVal)
    (mkV : List SymVal → SymVal) (heq_plug : ∀ v', C_wrap.plug v' = mkV (pre ++ C_i.plug v' :: post))
    (heq_F : F.atCtx C_wrap = (F.atIdx pre.length).atCtx C_i)
    (h_holeTy : ∀ τ_mid, τs[pre.length]? = some τ_mid → ∀ τ_sub,
      symValCtxHoleTy? env.krate C_i τ_mid = some τ_sub → symValCtxHoleTy? env.krate C_wrap τ_all = some τ_sub)
    (hlen_τ : τs.length = pre.length + 1 + post.length) (hlen_v : vs.length = pre.length + 1 + post.length)
    (hsym : ∀ σ, σ ∈ symsInCtx C_i → σ ∈ symsInCtx C_wrap) (hsymB : ∀ σ, σ ∈ symBsInCtx C_i → σ ∈ symBsInCtx C_wrap)
    (hpre_s : ∀ f ∈ pre, ∀ σ, f.containsSym σ = true → σ ∈ symsInCtx C_wrap) (hpost_s : ∀ f ∈ post, ∀ σ, f.containsSym σ = true → σ ∈ symsInCtx C_wrap)
    (hpre_b : ∀ f ∈ pre, ∀ σ, f.containsSymB σ = true → σ ∈ symBsInCtx C_wrap) (hpost_b : ∀ f ∈ post, ∀ σ, f.containsSymB σ = true → σ ∈ symBsInCtx C_wrap)
    (hshr : ∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → ctxEnclosesLoanShr ℓ C_wrap = true)
    (hrec : ∀ τ_mid v_mid,
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) (C_i.plug v_hole) τ_mid v_mid ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜symValCtxHoleTy? env.krate C_i τ_mid = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt ((F.atIdx pre.length).atCtx C_i) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx C_i → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx C_i → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx C_i → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt ((F.atIdx pre.length).atCtx C_i) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atIdx pre.length) (C_i.plug v_hole') τ_mid v_mid))
    (hrepack : ∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal)
        (τ_pre : List SymTy) (τ_mid : SymTy) (τ_post : List SymTy) (vs_pre : List LLBCVal) (v_mid : LLBCVal) (vs_post : List LLBCVal),
      τs = τ_pre ++ τ_mid :: τ_post → vs = vs_pre ++ v_mid :: vs_post → τ_pre.length = pre.length → vs_pre.length = pre.length →
      OwnValLoanFracList env L Γ' Γ_symB' S γt F 0
        (pre ++ C_i.plug v_hole' :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post) ⊢@{IProp GF}
      OwnValLoanFrac env L Γ' Γ_symB' S γt F (mkV (pre ++ C_i.plug v_hole' :: post)) τ_all v_llbc_all) :
    OwnValLoanFracList env L Γ Γ_symB S γt F 0 (pre ++ C_i.plug v_hole :: post) τs vs ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
        ⌜symValCtxHoleTy? env.krate C_wrap τ_all = some τ_sub⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C_wrap) v_hole τ_sub v_sub ∗
        (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
          ⌜(∀ σ, σ ∈ symsInCtx C_wrap → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx C_wrap → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
           (∀ σ e, σ ∈ symBsInCtx C_wrap → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
           (∀ ℓ, ctxEnclosesLoanShr ℓ C_wrap = true → S.ownsSnapFn (L ℓ) = false) ∧
           (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx C_wrap) v_hole' τ_sub v_sub -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt F (C_wrap.plug v_hole') τ_all v_llbc_all) := by
  obtain ⟨τ_pre, τ_mid, τ_post, hτ_eq, hτp, _⟩ := ovs_list_split_append hlen_τ
  obtain ⟨vs_pre, v_mid, vs_post, hv_eq, hvsp, _⟩ := ovs_list_split_append hlen_v
  have hget_mid : τs[pre.length]? = some τ_mid := by
    rw [hτ_eq, List.getElem?_append_right (by omega), hτp, Nat.sub_self]; rfl
  rw [heq_F, hτ_eq, hv_eq]
  refine (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
    τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvsp).1.trans ?_
  iintro ⟨Hmid, Hpre, Hpost⟩; irevert Hmid Hpost; rw [Nat.zero_add]; iintro Hmid Hpost
  icases (hrec τ_mid v_mid) $$ Hmid with ⟨%τ_sub, %v_sub, %hs_sub, Hsub, Hwand⟩
  iexists τ_sub, v_sub
  isplitr; · ipureintro; exact h_holeTy τ_mid hget_mid τ_sub hs_sub
  isplitl [Hsub]; · iexact Hsub
  iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'
  have hctx_list : OvsListCtxPreserves (pre ++ post) L L Γ Γ' Γ_symB Γ_symB' S S :=
    ⟨fun _ _ _ _ => rfl,
     fun g hg σ hs => by rcases List.mem_append.mp hg with hp | hq; exact hctx.1 σ (hpre_s g hp σ hs); exact hctx.1 σ (hpost_s g hq σ hs),
     fun g hg σ hs => by rcases List.mem_append.mp hg with hp | hq; exact hctx.2.1 σ (hpre_b g hp σ hs); exact hctx.2.1 σ (hpost_b g hq σ hs),
     fun g hg σ e hs hgB => ⟨fun _ _ => rfl,
       by rcases List.mem_append.mp hg with hp | hq; exact hctx.2.2.1 σ e (hpre_b g hp σ hs) hgB; exact hctx.2.2.1 σ e (hpost_b g hq σ hs) hgB,
       fun _ _ => rfl⟩,
     fun _ _ _ _ => rfl⟩
  ihave Hmid' := Hwand $$ %Γ' %Γ_symB' %v_hole' [] Hsub'
  · ipureintro; exact ⟨fun σ hs => hctx.1 σ (hsym σ hs), fun σ hs => hctx.2.1 σ (hsymB σ hs),
      fun σ e hs => hctx.2.2.1 σ e (hsymB σ hs), fun ℓ hl => hctx.2.2.2.1 ℓ (hshr ℓ hl), hctx.2.2.2.2⟩
  have hplug := ovsOwnValLoanFracList_plug_at0 env γt (F := F) pre (C_i.plug v_hole') post
    τ_pre τ_mid τ_post vs_pre v_mid vs_post .hole (F.atIdx pre.length) hτp hvsp hctx_list
  rw [BorShrFracMap.plugCtx_hole, symValCtxPath_hole] at hplug
  ihave Hout := hplug $$ Hmid' Hpre Hpost
  ihave Hout' := (OwnValLoanFracList_congr_ctx env γt
    (F₁ := F.plugPath [pre.length] (F.atIdx pre.length)) (F₂ := F)
    0 (pre ++ C_i.plug v_hole' :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
    (fun _ _ _ _ => rfl)
    (fun i _ p ℓ => BorShrFracMap.plugPath_atPath_self [pre.length] F ((0 + i) :: p) ℓ)).1 $$ Hout
  rw [heq_plug v_hole']
  iapply (hrepack Γ' Γ_symB' v_hole' τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_eq hv_eq hτp hvsp)
  iexact Hout'

private theorem expand_focus_holeTy_box_arm {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} (C_i : SymValCtx) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal)
    (hrec : ∀ τ_in v_in,
      OwnValLoanFrac env L Γ Γ_symB S γt F.atInner (C_i.plug v_hole) τ_in v_in ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜symValCtxHoleTy? env.krate C_i τ_in = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt (F.atInner.atCtx C_i) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx C_i → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx C_i → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx C_i → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atInner.atCtx C_i) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt F.atInner (C_i.plug v_hole') τ_in v_in)) :
    ∀ (τ : SymTy) (v_llbc : LLBCVal),
      OwnValLoanFrac env L Γ Γ_symB S γt F ((SymValCtx.box C_i).plug v_hole) τ v_llbc ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜symValCtxHoleTy? env.krate (.box C_i) τ = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx (.box C_i)) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx (.box C_i) → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx (.box C_i) → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx (.box C_i) → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ (.box C_i) = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx (.box C_i)) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt F ((SymValCtx.box C_i).plug v_hole') τ v_llbc) := by
  intro τ v_llbc; induction τ with
  | pattern base pat ih =>
    exact expand_focus_holeTy_pattern (fun h => by cases h) (fun _ _ h => by cases h) ih
  | box innerTy =>
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_box]
    cases v_llbc with
    | box p_heap inner_v =>
      refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).1.trans
        ((hrec innerTy inner_v).trans ?_)
      iintro ⟨%τ_sub, %v_sub, %hs, Hsub, Hwand⟩; iexists τ_sub, v_sub
      isplitr; · { ipureintro; simpa [symValCtxHoleTy?, ovsStripPatternsCore] using hs }
      isplitl [Hsub]; · { iexact Hsub }
      iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'
      iapply (OwnValLoanFrac_box_iff env L Γ' Γ_symB' S γt F (C_i.plug v_hole') innerTy p_heap inner_v).2
      iapply Hwand $$ %Γ' %Γ_symB' %v_hole' [] Hsub'; ipureintro
      exact ⟨fun σ hs' => hctx.1 σ (by simpa [symsInCtx, collectInCtx] using hs'),
        fun σ hs' => hctx.2.1 σ (by simpa [symBsInCtx, collectInCtx] using hs'),
        fun σ e hs' => hctx.2.2.1 σ e (by simpa [symBsInCtx, collectInCtx] using hs'), hctx.2.2.2⟩
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

private theorem expand_focus_holeTy_borrowMut_arm {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} (ℓ : LLBC.Loan) (C_i : SymValCtx) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal)
    (hrec : ∀ τ_in v_in,
      OwnValLoanFrac env L Γ Γ_symB S γt F.atInner (C_i.plug v_hole) τ_in v_in ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜symValCtxHoleTy? env.krate C_i τ_in = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt (F.atInner.atCtx C_i) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx C_i → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx C_i → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx C_i → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atInner.atCtx C_i) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt F.atInner (C_i.plug v_hole') τ_in v_in)) :
    ∀ (τ : SymTy) (v_llbc : LLBCVal),
      OwnValLoanFrac env L Γ Γ_symB S γt F ((SymValCtx.borrowMut ℓ C_i).plug v_hole) τ v_llbc ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜symValCtxHoleTy? env.krate (.borrowMut ℓ C_i) τ = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx (.borrowMut ℓ C_i)) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx (.borrowMut ℓ C_i) → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx (.borrowMut ℓ C_i) → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx (.borrowMut ℓ C_i) → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ₀, ctxEnclosesLoanShr ℓ₀ (.borrowMut ℓ C_i) = true → S.ownsSnapFn (L ℓ₀) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx (.borrowMut ℓ C_i)) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt F ((SymValCtx.borrowMut ℓ C_i).plug v_hole') τ v_llbc) := by
  intro τ v_llbc; induction τ with
  | pattern base pat ih =>
    exact expand_focus_holeTy_pattern (fun h => by cases h) (fun _ _ h => by cases h) ih
  | ref ρ innerTy rk =>
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_borrowMut]
    cases rk with
    | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | Mut =>
      cases hsz : isUnsizedTarget env innerTy with
      | false =>
        refine (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v_hole) ρ innerTy v_llbc hsz).1.trans ?_
        iintro ⟨%v_in, %heq, Hmid⟩
        icases (hrec innerTy v_in) $$ Hmid with ⟨%τ_sub, %v_sub, %hs, Hsub, Hwand⟩
        iexists τ_sub, v_sub
        isplitr; · { ipureintro; simpa [symValCtxHoleTy?, ovsStripPatternsCore] using hs }
        isplitl [Hsub]; · { iexact Hsub }
        iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'
        iapply (OwnValLoanFrac_borrowMut_sized_iff env L Γ' Γ_symB' S γt F ℓ (C_i.plug v_hole') ρ innerTy v_llbc hsz).2
        iexists v_in; isplitr; · { ipureintro; exact heq }; iapply Hwand $$ %Γ' %Γ_symB' %v_hole' [] Hsub'
        ipureintro; exact ⟨fun σ hs' => hctx.1 σ (by simpa [symsInCtx, collectInCtx] using hs'),
          fun σ hs' => hctx.2.1 σ (by simpa [symBsInCtx, collectInCtx] using hs'),
          fun σ e hs' => hctx.2.2.1 σ e (by simpa [symBsInCtx, collectInCtx] using hs'), hctx.2.2.2⟩
      | true =>
        cases hsem : env.resolveSem? innerTy with
        | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hsz, hsem]; iintro %hf; cases hf
        | some I =>
          have hunsized : I.resolvedTy.pointee.layout.isSized = false := by simp only [isUnsizedTarget, hsem, Bool.not_eq_true'] at hsz; exact hsz
          by_cases hC : C_i = .hole
          · subst hC; simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole]
            refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ v_hole ρ innerTy v_llbc hsem hunsized).1.trans ?_
            iintro ⟨%ℓ_w, %p', %v_in, %hv, #Haddr, Hdisj, Hpl, Hmid⟩
            iexists innerTy, v_in; isplitr; · { ipureintro; simp [symValCtxHoleTy?, ovsStripPatternsCore] }
            isplitl [Hmid]; · { iexact Hmid }
            iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'
            iapply (OwnValLoanFrac_borrowMut_unsized_iff env L Γ' Γ_symB' S γt F ℓ v_hole' ρ innerTy v_llbc hsem hunsized).2
            iexists ℓ_w, p', v_in; isplitr; · { ipureintro; exact hv }; isplitr; · { iexact Haddr }
            isplitl [Hdisj]
            · icases Hdisj with (%hlw | Hrest)
              · ileft; ipureintro; exact hlw
              · iright; icases Hrest with ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Hat, #Hpm, %hm⟩
                rcases hm with ⟨hm1, hm2, hm3, _, hm4⟩
                iexists p_thin, N, arrMiniTy, id, off; isplitr; · { iexact Hat }; isplitr; · { iexact Hpm }
                ipureintro; refine ⟨hm1, hm2, hm3, ?_, hm4⟩
                rcases hctx.2.2.2.2 with hszf | hvh
                · rw [hsz] at hszf; cases hszf
                · cases v_hole' <;> simp_all
            isplitl [Hpl]; · { iexact Hpl }; iexact Hsub'
          · refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v_hole) ρ innerTy v_llbc hsem hunsized).1.trans ?_
            iintro ⟨%ℓ_w, %p', %v_in, %hv, #Haddr, Hdisj, Hpl, Hmid⟩
            icases (hrec innerTy v_in) $$ Hmid with ⟨%τ_sub, %v_sub, %hs, Hsub, Hwand⟩
            iexists τ_sub, v_sub; isplitr; · { ipureintro; simpa [symValCtxHoleTy?, ovsStripPatternsCore] using hs }
            isplitl [Hsub]; · { iexact Hsub }
            iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'
            iapply (OwnValLoanFrac_borrowMut_unsized_iff env L Γ' Γ_symB' S γt F ℓ (C_i.plug v_hole') ρ innerTy v_llbc hsem hunsized).2
            iexists ℓ_w, p', v_in; isplitr; · { ipureintro; exact hv }; isplitr; · { iexact Haddr }
            isplitl [Hdisj]
            · icases Hdisj with (%hlw | Hrest)
              · ileft; ipureintro; exact hlw
              · iright; icases Hrest with ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Hat, #Hpm, %hm⟩
                rcases hm with ⟨hm1, hm2, hm3, hmatch, hm4⟩
                iexists p_thin, N, arrMiniTy, id, off; isplitr; · { iexact Hat }; isplitr; · { iexact Hpm }
                ipureintro; refine ⟨hm1, hm2, hm3, ?_, hm4⟩
                cases C_i with
                | hole => exact absurd rfl hC
                | slice _ _ _ _ => simp [SymValCtx.plug] at hmatch ⊢; exact hmatch
                | box _ | borrowMut _ _ | loanShr _ _ | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ => dsimp only [SymValCtx.plug]; try trivial
            isplitl [Hpl]; · { iexact Hpl }
            iapply Hwand $$ %Γ' %Γ_symB' %v_hole' [] Hsub'; ipureintro
            exact ⟨fun σ hs' => hctx.1 σ (by simpa [symsInCtx, collectInCtx] using hs'),
              fun σ hs' => hctx.2.1 σ (by simpa [symBsInCtx, collectInCtx] using hs'),
              fun σ e hs' => hctx.2.2.1 σ e (by simpa [symBsInCtx, collectInCtx] using hs'), hctx.2.2.2⟩
  | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

private theorem expand_focus_holeTy_loanShr_arm {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} (ℓ : LLBC.Loan) (C_i : SymValCtx) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal)
    (hno : ∀ ℓ₀, ctxEnclosesLoanShr ℓ₀ (.loanShr ℓ C_i) = true → S.ownsSnapFn (L ℓ₀) = false)
    (hrec : ∀ τ_in v_in,
      OwnValLoanFrac env L Γ Γ_symB S γt F.atInner (C_i.plug v_hole) τ_in v_in ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜symValCtxHoleTy? env.krate C_i τ_in = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt (F.atInner.atCtx C_i) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx C_i → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx C_i → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx C_i → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atInner.atCtx C_i) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt F.atInner (C_i.plug v_hole') τ_in v_in)) :
    ∀ (τ : SymTy) (v_llbc : LLBCVal),
      OwnValLoanFrac env L Γ Γ_symB S γt F ((SymValCtx.loanShr ℓ C_i).plug v_hole) τ v_llbc ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜symValCtxHoleTy? env.krate (.loanShr ℓ C_i) τ = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx (.loanShr ℓ C_i)) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx (.loanShr ℓ C_i) → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx (.loanShr ℓ C_i) → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx (.loanShr ℓ C_i) → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ₀, ctxEnclosesLoanShr ℓ₀ (.loanShr ℓ C_i) = true → S.ownsSnapFn (L ℓ₀) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx (.loanShr ℓ C_i)) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt F ((SymValCtx.loanShr ℓ C_i).plug v_hole') τ v_llbc) := by
  intro τ v_llbc
  have hns : S.ownsSnapFn (L ℓ) = false := hno ℓ (by simp [ctxEnclosesLoanShr])
  simp only [SymValCtx.plug, BorShrFracMap.atCtx_loanShr]; cases hp : S.get? (L ℓ) with
  | none =>
    refine (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v_hole) τ v_llbc hp).1.trans ?_
    iintro ⟨%u_snap, %hv, Hmid⟩
    icases (hrec τ u_snap) $$ Hmid with ⟨%τ_sub, %v_sub, %hs, Hsub, Hwand⟩
    iexists τ_sub, v_sub; isplitr; · { ipureintro; exact hs }
    isplitl [Hsub]; · { iexact Hsub }
    iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'
    iapply (OwnValLoanFrac_loanShr_unfolded_iff env L Γ' Γ_symB' S γt F ℓ (C_i.plug v_hole') τ v_llbc hp).2
    iexists u_snap; isplitr; · { ipureintro; exact hv }; iapply Hwand $$ %Γ' %Γ_symB' %v_hole' [] Hsub'
    ipureintro; exact ⟨fun σ hs' => hctx.1 σ (by simpa [symsInCtx, collectInCtx] using hs'),
      fun σ hs' => hctx.2.1 σ (by simpa [symBsInCtx, collectInCtx] using hs'),
      fun σ e hs' => hctx.2.2.1 σ e (by simpa [symBsInCtx, collectInCtx] using hs'),
      fun ℓ' hl => hctx.2.2.2.1 ℓ' (by simp [ctxEnclosesLoanShr, hl]), hctx.2.2.2.2⟩
  | some pin =>
    have hos : pin.ownsSnap = false := by simpa [ShrLoanPin.ownsSnapFn, hp] using hns
    refine (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v_hole) τ v_llbc hp hos).1.trans ?_
    iintro ⟨%hv, Hmid⟩
    icases (hrec τ pin.valLlbc) $$ Hmid with ⟨%τ_sub, %v_sub, %hs, Hsub, Hwand⟩
    iexists τ_sub, v_sub; isplitr; · { ipureintro; exact hs }
    isplitl [Hsub]; · { iexact Hsub }
    iintro %Γ' %Γ_symB' %v_hole' %hctx Hsub'
    iapply (OwnValLoanFrac_loanShr_compound_iff env L Γ' Γ_symB' S γt F ℓ (C_i.plug v_hole') τ v_llbc hp hos).2
    isplitr; · { ipureintro; exact hv }; iapply Hwand $$ %Γ' %Γ_symB' %v_hole' [] Hsub'
    ipureintro; exact ⟨fun σ hs' => hctx.1 σ (by simpa [symsInCtx, collectInCtx] using hs'),
      fun σ hs' => hctx.2.1 σ (by simpa [symBsInCtx, collectInCtx] using hs'),
      fun σ e hs' => hctx.2.2.1 σ e (by simpa [symBsInCtx, collectInCtx] using hs'),
      fun ℓ' hl => hctx.2.2.2.1 ℓ' (by simp [ctxEnclosesLoanShr, hl]), hctx.2.2.2.2⟩

private theorem expand_focus_holeTy_tuple_arm {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal)
    (hrec : ∀ τ_in v_in,
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) (C_i.plug v_hole) τ_in v_in ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜symValCtxHoleTy? env.krate C_i τ_in = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt ((F.atIdx pre.length).atCtx C_i) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx C_i → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx C_i → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx C_i → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt ((F.atIdx pre.length).atCtx C_i) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atIdx pre.length) (C_i.plug v_hole') τ_in v_in)) :
    ∀ (τ : SymTy) (v_llbc : LLBCVal),
      OwnValLoanFrac env L Γ Γ_symB S γt F ((SymValCtx.tuple pre C_i post).plug v_hole) τ v_llbc ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜symValCtxHoleTy? env.krate (.tuple pre C_i post) τ = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx (.tuple pre C_i post)) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx (.tuple pre C_i post) → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx (.tuple pre C_i post) → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx (.tuple pre C_i post) → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ (.tuple pre C_i post) = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx (.tuple pre C_i post)) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt F ((SymValCtx.tuple pre C_i post).plug v_hole') τ v_llbc) := by
  intro τ v_llbc; induction τ with
  | pattern base pat ih =>
    exact expand_focus_holeTy_pattern (fun h => by cases h) (fun _ _ h => by cases h) ih
  | tuple τs =>
    cases v_llbc with
    | tuple vs =>
      simp only [SymValCtx.plug]; refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F _ τs vs).1.trans ?_
      iintro ⟨%hlp, Hlist⟩; rcases hlp with ⟨hl1, hl2⟩
      have hlen_p : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
      have hwrap := expand_focus_holeTy_list_wrap (env := env) (L := L) (S := S) (.tuple pre C_i post) pre C_i post v_hole τs vs (.tuple τs) (.tuple vs) SymVal.tuple (fun _ => rfl)
        (BorShrFracMap.atCtx_tuple pre C_i post F)
        (fun τ_m hg τ_sub hs => by simp [symValCtxHoleTy?, ovsStripPatternsCore, hg, hs])
        (hl1.symm.trans hlen_p) (hl2.trans hlen_p)
        (fun _ h => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl h)) (fun _ h => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h))
        (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩)
        (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩))
        (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩)
        (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩))
        (fun _ h => h) hrec
        (fun Γ' ΓB' v' τp τm τq vp vm vq hte hve h1 h2 => by
          rw [hte, hve]; iintro H; iapply (OwnValLoanFrac_tuple_iff env L Γ' ΓB' S γt F (pre ++ C_i.plug v' :: post) (τp ++ τm :: τq) (vp ++ vm :: vq)).2
          isplitr; · { ipureintro; have htl := congrArg List.length hte; have hvl := congrArg List.length hve; rw [hl1.symm.trans hlen_p] at htl; rw [hl2.trans hlen_p] at hvl; simp [h1, h2] at htl hvl ⊢; exact ⟨by omega, by omega⟩ }; iexact H)
      dsimp only [SymValCtx.plug] at hwrap; iapply hwrap; iexact Hlist
    | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | adt id rs ts cs trs =>
    cases hst : structFieldSymTys? env.krate id rs ts cs trs with
    | none => cases v_llbc <;> (simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hst]; iintro %hf; cases hf)
    | some fTys =>
      cases v_llbc with
      | tuple vs =>
        simp only [SymValCtx.plug]; refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F _ id rs ts cs trs vs hst).1.trans ?_
        iintro ⟨%hlp, Hlist⟩; rcases hlp with ⟨hl1, hl2⟩
        have hlen_p : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        have hwrap := expand_focus_holeTy_list_wrap (env := env) (L := L) (S := S) (.tuple pre C_i post) pre C_i post v_hole fTys vs (.adt id rs ts cs trs) (.tuple vs) SymVal.tuple (fun _ => rfl)
          (BorShrFracMap.atCtx_tuple pre C_i post F)
          (fun τ_m hg τ_sub hs => by simp [symValCtxHoleTy?, ovsStripPatternsCore, hst, hg, hs])
          (hl1.symm.trans hlen_p) (hl2.trans hlen_p)
          (fun _ h => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl h)) (fun _ h => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h))
          (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩)
          (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩))
          (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩)
          (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩))
          (fun _ h => h) hrec
          (fun Γ' ΓB' v' τp τm τq vp vm vq hte hve h1 h2 => by
            rw [hve]; iintro H; iapply (OwnValLoanFrac_struct_iff env L Γ' ΓB' S γt F (pre ++ C_i.plug v' :: post) id rs ts cs trs (vp ++ vm :: vq) hst).2
            isplitr; · { ipureintro; have htl := congrArg List.length hte; have hvl := congrArg List.length hve; rw [hl1.symm.trans hlen_p] at htl; rw [hl2.trans hlen_p] at hvl; simp [hte, h1, h2] at htl hvl ⊢; exact ⟨by omega, by omega⟩ }; rw [hte]; iexact H)
        dsimp only [SymValCtx.plug] at hwrap; iapply hwrap; iexact Hlist
      | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

private theorem expand_focus_holeTy_variant_arm {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} (tyId : TypeDeclId) (vid : VariantId) (disc : Int)
    (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal)
    (hrec : ∀ τ_in v_in,
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) (C_i.plug v_hole) τ_in v_in ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜symValCtxHoleTy? env.krate C_i τ_in = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt ((F.atIdx pre.length).atCtx C_i) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx C_i → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx C_i → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx C_i → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt ((F.atIdx pre.length).atCtx C_i) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atIdx pre.length) (C_i.plug v_hole') τ_in v_in)) :
    ∀ (τ : SymTy) (v_llbc : LLBCVal),
      OwnValLoanFrac env L Γ Γ_symB S γt F ((SymValCtx.variant tyId vid disc pre C_i post).plug v_hole) τ v_llbc ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜symValCtxHoleTy? env.krate (.variant tyId vid disc pre C_i post) τ = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx (.variant tyId vid disc pre C_i post)) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx (.variant tyId vid disc pre C_i post) → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx (.variant tyId vid disc pre C_i post) → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx (.variant tyId vid disc pre C_i post) → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ (.variant tyId vid disc pre C_i post) = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx (.variant tyId vid disc pre C_i post)) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt F ((SymValCtx.variant tyId vid disc pre C_i post).plug v_hole') τ v_llbc) := by
  intro τ v_llbc; induction τ with
  | pattern base pat ih =>
    exact expand_focus_holeTy_pattern (fun h => by cases h) (fun _ _ h => by cases h) ih
  | adt id rs ts cs trs =>
    cases v_llbc with
    | variant d' vs =>
      by_cases hcond : tyId = id ∧ disc = d'
      · rcases hcond with ⟨rfl, rfl⟩
        cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
        | none => cases vs <;> (simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]; iintro %hf; cases hf)
        | some vTys =>
          simp only [SymValCtx.plug]; refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc _ rs ts cs trs vs hen).1.trans ?_
          iintro ⟨%hlp, Hlist⟩; rcases hlp with ⟨hl1, hl2⟩
          have hlen_p : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
          have hwrap := expand_focus_holeTy_list_wrap (env := env) (L := L) (S := S) (.variant tyId vid disc pre C_i post) pre C_i post v_hole vTys vs (.adt tyId rs ts cs trs) (.variant disc vs) (SymVal.variant tyId vid disc) (fun _ => rfl)
            (BorShrFracMap.atCtx_variant tyId vid disc pre C_i post F)
            (fun τ_m hg τ_sub hs => by simp [symValCtxHoleTy?, ovsStripPatternsCore, hen, hg, hs])
            (hl1.symm.trans hlen_p) (hl2.trans hlen_p)
            (fun _ h => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl h)) (fun _ h => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h))
            (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩)
            (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩))
            (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩)
            (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩))
            (fun _ h => h) hrec
            (fun Γ' ΓB' v' τp τm τq vp vm vq hte hve h1 h2 => by
              rw [hve]; iintro H; iapply (OwnValLoanFrac_variant_iff env L Γ' ΓB' S γt F tyId vid disc (pre ++ C_i.plug v' :: post) rs ts cs trs (vp ++ vm :: vq) hen).2
              isplitr; · { ipureintro; have htl := congrArg List.length hte; have hvl := congrArg List.length hve; rw [hl1.symm.trans hlen_p] at htl; rw [hl2.trans hlen_p] at hvl; simp [hte, h1, h2] at htl hvl ⊢; exact ⟨by omega, by omega⟩ }; rw [hte]; iexact H)
          dsimp only [SymValCtx.plug] at hwrap; iapply hwrap; iexact Hlist
      · have hcond_f : (tyId == id && disc == d') = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_cases h1 : tyId = id
          · right; intro h2; exact hcond ⟨h1, h2⟩
          · left; exact h1
        simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
    | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

private theorem expand_focus_holeTy_array_arm {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} (elemTy : SymTy) (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal)
    (hrec : ∀ τ_in v_in,
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) (C_i.plug v_hole) τ_in v_in ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜symValCtxHoleTy? env.krate C_i τ_in = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt ((F.atIdx pre.length).atCtx C_i) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx C_i → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx C_i → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx C_i → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt ((F.atIdx pre.length).atCtx C_i) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atIdx pre.length) (C_i.plug v_hole') τ_in v_in)) :
    ∀ (τ : SymTy) (v_llbc : LLBCVal),
      OwnValLoanFrac env L Γ Γ_symB S γt F ((SymValCtx.array elemTy pre C_i post).plug v_hole) τ v_llbc ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜symValCtxHoleTy? env.krate (.array elemTy pre C_i post) τ = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx (.array elemTy pre C_i post)) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx (.array elemTy pre C_i post) → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx (.array elemTy pre C_i post) → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx (.array elemTy pre C_i post) → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ (.array elemTy pre C_i post) = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx (.array elemTy pre C_i post)) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt F ((SymValCtx.array elemTy pre C_i post).plug v_hole') τ v_llbc) := by
  intro τ v_llbc; induction τ with
  | pattern base pat ih =>
    exact expand_focus_holeTy_pattern (fun h => by cases h) (fun _ _ h => by cases h) ih
  | array elemTy' len =>
    cases v_llbc with
    | array vs =>
      simp only [SymValCtx.plug]; refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' _ len vs).1.trans ?_
      iintro ⟨%hlp, Hlist⟩; rcases hlp with ⟨hl1, hl2⟩
      have hlen_p : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
      irevert Hlist; rw [hlen_p, ovs_replicate_split elemTy' pre.length post.length]; iintro Hlist
      have hwrap := expand_focus_holeTy_list_wrap (env := env) (L := L) (S := S) (.array elemTy pre C_i post) pre C_i post v_hole
        (List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy') vs (.array elemTy' len) (.array vs) (.array elemTy) (fun _ => rfl)
        (BorShrFracMap.atCtx_array elemTy pre C_i post F)
        (fun τ_m hg τ_sub hs => by
          have hget : (List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy')[pre.length]? = some elemTy' := by
            rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]; rfl
          rw [hget] at hg; injection hg with he_tm; subst he_tm
          simpa [symValCtxHoleTy?, ovsStripPatternsCore] using hs)
        (by simp; omega) (hl2.trans hlen_p)
        (fun _ h => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl h)) (fun _ h => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h))
        (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩)
        (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩))
        (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩)
        (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩))
        (fun _ h => h) hrec
        (fun Γ' ΓB' v' τp τm τq vp vm vq hte hve h1 h2 => by
          rw [hve]; iintro H; iapply (OwnValLoanFrac_array_iff env L Γ' ΓB' S γt F elemTy elemTy' (pre ++ C_i.plug v' :: post) len (vp ++ vm :: vq)).2
          have hvl : vq.length = post.length := by have h := hl2.trans hlen_p; simp [hve, h2] at h; omega
          have hlp' : (pre ++ C_i.plug v' :: post).length = pre.length + 1 + post.length := by simp; omega
          isplitr; · { ipureintro; exact ⟨by omega, by simp [h2, hvl]⟩ }
          rw [hlp', ovs_replicate_split elemTy' pre.length post.length, ← hte]; iexact H)
      dsimp only [SymValCtx.plug] at hwrap; iapply hwrap; iexact Hlist
    | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

private theorem expand_focus_holeTy_slice_arm {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} (elemTy : SymTy) (pre : List SymVal) (C_i : SymValCtx) (post : List SymVal)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal)
    (hrec : ∀ τ_in v_in,
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) (C_i.plug v_hole) τ_in v_in ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜symValCtxHoleTy? env.krate C_i τ_in = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt ((F.atIdx pre.length).atCtx C_i) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx C_i → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx C_i → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx C_i → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C_i = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt ((F.atIdx pre.length).atCtx C_i) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atIdx pre.length) (C_i.plug v_hole') τ_in v_in)) :
    ∀ (τ : SymTy) (v_llbc : LLBCVal),
      OwnValLoanFrac env L Γ Γ_symB S γt F ((SymValCtx.slice elemTy pre C_i post).plug v_hole) τ v_llbc ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜symValCtxHoleTy? env.krate (.slice elemTy pre C_i post) τ = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx (.slice elemTy pre C_i post)) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx (.slice elemTy pre C_i post) → Γ'.get? σ = Γ.get? σ) ∧ (∀ σ, σ ∈ symBsInCtx (.slice elemTy pre C_i post) → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx (.slice elemTy pre C_i post) → Γ_symB.get? σ = some e → ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ (.slice elemTy pre C_i post) = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx (.slice elemTy pre C_i post)) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt F ((SymValCtx.slice elemTy pre C_i post).plug v_hole') τ v_llbc) := by
  intro τ v_llbc; induction τ with
  | pattern base pat ih =>
    exact expand_focus_holeTy_pattern (fun h => by cases h) (fun _ _ h => by cases h) ih
  | slice elemTy' =>
    cases v_llbc with
    | slice vs =>
      simp only [SymValCtx.plug]; refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' _ vs).1.trans ?_
      iintro ⟨%hl, Hlist⟩
      have hlen_p : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
      irevert Hlist; rw [hlen_p, ovs_replicate_split elemTy' pre.length post.length]; iintro Hlist
      have hwrap := expand_focus_holeTy_list_wrap (env := env) (L := L) (S := S) (.slice elemTy pre C_i post) pre C_i post v_hole
        (List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy') vs (.slice elemTy') (.slice vs) (.slice elemTy) (fun _ => rfl)
        (BorShrFracMap.atCtx_slice elemTy pre C_i post F)
        (fun τ_m hg τ_sub hs => by
          have hget : (List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy')[pre.length]? = some elemTy' := by
            rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]; rfl
          rw [hget] at hg; injection hg with he_tm; subst he_tm
          simpa [symValCtxHoleTy?, ovsStripPatternsCore] using hs)
        (by simp; omega) (hl.trans hlen_p)
        (fun _ h => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl h)) (fun _ h => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h))
        (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩)
        (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩))
        (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩)
        (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩))
        (fun _ h => h) hrec
        (fun Γ' ΓB' v' τp τm τq vp vm vq hte hve _ h2 => by
          rw [hve]; iintro H; iapply (OwnValLoanFrac_slice_iff env L Γ' ΓB' S γt F elemTy elemTy' (pre ++ C_i.plug v' :: post) (vp ++ vm :: vq)).2
          have hvl : vq.length = post.length := by have h := hl.trans hlen_p; simp [hve, h2] at h; omega
          have hlp' : (pre ++ C_i.plug v' :: post).length = pre.length + 1 + post.length := by simp; omega
          isplitr; · { ipureintro; simp [h2, hvl] }; rw [hlp', ovs_replicate_split elemTy' pre.length post.length, ← hte]; iexact H)
      dsimp only [SymValCtx.plug] at hwrap; iapply hwrap; iexact Hlist
    | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | array elemTy' len =>
    cases v_llbc with
    | array vs =>
      simp only [SymValCtx.plug]; refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' _ len vs).1.trans ?_
      iintro ⟨%hlp, Hlist⟩; rcases hlp with ⟨hl1, hl2⟩
      have hlen_p : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
      irevert Hlist; rw [hlen_p, ovs_replicate_split elemTy' pre.length post.length]; iintro Hlist
      have hwrap := expand_focus_holeTy_list_wrap (env := env) (L := L) (S := S) (.slice elemTy pre C_i post) pre C_i post v_hole
        (List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy') vs (.array elemTy' len) (.array vs) (.slice elemTy) (fun _ => rfl)
        (BorShrFracMap.atCtx_slice elemTy pre C_i post F)
        (fun τ_m hg τ_sub hs => by
          have hget : (List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy')[pre.length]? = some elemTy' := by
            rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]; rfl
          rw [hget] at hg; injection hg with he_tm; subst he_tm
          simpa [symValCtxHoleTy?, ovsStripPatternsCore] using hs)
        (by simp; omega) (hl2.trans hlen_p)
        (fun _ h => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inl h)) (fun _ h => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inl h))
        (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩)
        (fun f h σ hs => by simp [symsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symsInVal_iff σ f).mpr hs⟩))
        (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩)
        (fun f h σ hs => by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨f, h, (mem_symBsInVal_iff σ f).mpr hs⟩))
        (fun _ h => h) hrec
        (fun Γ' ΓB' v' τp τm τq vp vm vq hte hve _ h2 => by
          rw [hve]; iintro H; iapply (OwnValLoanFrac_slice_at_array_iff env L Γ' ΓB' S γt F elemTy elemTy' (pre ++ C_i.plug v' :: post) len (vp ++ vm :: vq)).2
          have hvl : vq.length = post.length := by have h := hl2.trans hlen_p; simp [hve, h2] at h; omega
          have hlp' : (pre ++ C_i.plug v' :: post).length = pre.length + 1 + post.length := by simp; omega
          isplitr; · { ipureintro; exact ⟨by omega, by simp [h2, hvl]⟩ }; rw [hlp', ovs_replicate_split elemTy' pre.length post.length, ← hte]; iexact H)
      dsimp only [SymValCtx.plug] at hwrap; iapply hwrap; iexact Hlist
    | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => simp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

/-- Strengthening of `expand_focus_ctx` tracking `symValCtxHoleTy? env.krate C τ = some τ_sub`. -/
theorem expand_focus_ctx_holeTy {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} :
    ∀ (C : SymValCtx) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
      (∀ ℓ, ctxEnclosesLoanShr ℓ C = true → S.ownsSnapFn (L ℓ) = false) →
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
          ⌜symValCtxHoleTy? env.krate C τ = some τ_sub⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
          (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv) (v_hole' : SymVal),
            ⌜(∀ σ, σ ∈ symsInCtx C → Γ'.get? σ = Γ.get? σ) ∧
             (∀ σ, σ ∈ symBsInCtx C → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
             (∀ σ e, σ ∈ symBsInCtx C → Γ_symB.get? σ = some e →
               ∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
             (∀ ℓ, ctxEnclosesLoanShr ℓ C = true → S.ownsSnapFn (L ℓ) = false) ∧
             (isUnsizedTarget env τ_sub = false ∨ match v_hole' with | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False)⌝ -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt (F.atCtx C) v_hole' τ_sub v_sub -∗
            OwnValLoanFrac env L Γ' Γ_symB' S γt F (C.plug v_hole') τ v_llbc)
  | .hole, _, _, _, _, _, τ, v_llbc, _ => by
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole, symValCtxHoleTy?]
    iintro H; iexists τ, v_llbc; isplitr; · { ipureintro; rfl }; isplitl [H]; · { iexact H }
    iintro %Γ' %Γ_symB' %v_hole' _ H'; iexact H'
  | .box C_i, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno =>
    expand_focus_holeTy_box_arm C_i Γ Γ_symB γt F v_hole (fun τ_in v_in => expand_focus_ctx_holeTy C_i Γ Γ_symB γt F.atInner v_hole τ_in v_in hno) τ v_llbc
  | .borrowMut ℓ C_i, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno =>
    expand_focus_holeTy_borrowMut_arm ℓ C_i Γ Γ_symB γt F v_hole (fun τ_in v_in => expand_focus_ctx_holeTy C_i Γ Γ_symB γt F.atInner v_hole τ_in v_in hno) τ v_llbc
  | .loanShr ℓ C_i, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno =>
    expand_focus_holeTy_loanShr_arm ℓ C_i Γ Γ_symB γt F v_hole hno
      (fun τ_in v_in => expand_focus_ctx_holeTy C_i Γ Γ_symB γt F.atInner v_hole τ_in v_in (fun ℓ' h => hno ℓ' (by simp [ctxEnclosesLoanShr, h])))
      τ v_llbc
  | .tuple pre C_i post, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno =>
    expand_focus_holeTy_tuple_arm pre C_i post Γ Γ_symB γt F v_hole (fun τ_in v_in => expand_focus_ctx_holeTy C_i Γ Γ_symB γt (F.atIdx pre.length) v_hole τ_in v_in hno) τ v_llbc
  | .variant tyId vid disc pre C_i post, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno =>
    expand_focus_holeTy_variant_arm tyId vid disc pre C_i post Γ Γ_symB γt F v_hole (fun τ_in v_in => expand_focus_ctx_holeTy C_i Γ Γ_symB γt (F.atIdx pre.length) v_hole τ_in v_in hno) τ v_llbc
  | .array elemTy pre C_i post, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno =>
    expand_focus_holeTy_array_arm elemTy pre C_i post Γ Γ_symB γt F v_hole (fun τ_in v_in => expand_focus_ctx_holeTy C_i Γ Γ_symB γt (F.atIdx pre.length) v_hole τ_in v_in hno) τ v_llbc
  | .slice elemTy pre C_i post, Γ, Γ_symB, γt, F, v_hole, τ, v_llbc, hno =>
    expand_focus_holeTy_slice_arm elemTy pre C_i post Γ Γ_symB γt F v_hole (fun τ_in v_in => expand_focus_ctx_holeTy C_i Γ Γ_symB γt (F.atIdx pre.length) v_hole τ_in v_in hno) τ v_llbc


end ReorgSoundExpandAdtTargetSec

end Aeneas.IrisWP

