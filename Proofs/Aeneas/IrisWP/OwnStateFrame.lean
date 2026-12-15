/-
  Wave-3B Frame-Slot, `DropGlueRootSlot`, `AnonSlot`, & `BoxDerefPtrCoherence` (`Aeneas.IrisWP.OwnStateFrame`).

  Parallel companion to `Proofs.Aeneas.IrisWP.OwnStateCore` feeding `M47` `Proofs.Aeneas.IrisWP.OwnState`
  (`AENEAS_LLBC_PORT_PLAN.md` §5.2.2 `L642-645`, §5.2.4 `L682-685`, `RV1-P0-4`, `RV3-P1-2`):
  - **Section 1**: `ExtTreeMap.toList` permutation bridges & `LocalPlaceCompat` helpers.
  - **Section 2**: `DropGlueRootSlotCfg` & `DropGlueRootSlot` optional local-`1` raw-pointer override
      for `drop_glue` functions (`M65`), plus entry initialization and `FinalSymDropGlue` `deinitPlace`
      extraction.
  - **Section 3**: `OwnLocalSlot` & `OwnLocalSlots` (`LLBCFrame` `locOwn γf` non-duplication for
      `.live`, `.dead` return/arg slots `x = 0 ∨ x ≤ argCount`, and `.dead` user locals `x > argCount`),
      with focus, update, `StorageLive`, `StorageDead`, congruence, and `substLoan` lemmas.
  - **Section 4**: `OwnAnonSlot` & `OwnAnonSlots` (`Ω.anons`) with alloc, extract, focus, update,
      congruence, and `substLoan` lemmas.
  - **Section 5**: `BoxDerefPtrCoherence` (`[G-BoxDerefPtr]` + persistent `localPlace` / heap-slot
      coherence) & moved-out `Box` (`SymVal.box (.bot innerTy)`) extraction for `M61`.
  - **Section 6**: `lupd_local_ownValPlace_acc` & `lupd_locals_ownValPlace_acc` re-entrant `LUpd`
      place-focus accessors, plus silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.OwnVal
import Proofs.Aeneas.IrisWP.OwnValSplitCore
import Proofs.LLBC.Frame
import Proofs.LLBC.InstCtx
import Proofs.Aeneas.Sym.SemanticsITree
import Proofs.Aeneas.Sym.StateWF.CountingWF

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

/-! ## Section 1: `ExtTreeMap` Permutation Bridges & Frame Runtime Helpers -/

section ExtTreeMapAndFrameHelpers

private theorem osf_extTreeMap_erase_cons_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v : β} (hm : m[k]? = some v) :
    m.toList.Perm ((k, v) :: (m.erase k).toList) := by
  have hnd1 := cntExtTreeMap_toList_nodup m
  have hnd_er := cntExtTreeMap_toList_nodup (m.erase k)
  have hnotin : (k, v) ∉ (m.erase k).toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
    simp
  have hnd2 : ((k, v) :: (m.erase k).toList).Nodup := List.nodup_cons.mpr ⟨hnotin, hnd_er⟩
  apply cntPerm_of_nodup_iff hnd1 hnd2
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_cons,
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro hk'
    by_cases heq : k' = k
    · subst heq; rw [hm] at hk'; cases hk'; exact Or.inl rfl
    · exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm heq, hk'])
  · rintro (heq | hmem)
    · cases heq; exact hm
    · split at hmem
      · cases hmem
      · exact hmem

private theorem osf_extTreeMap_insert_none_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} (v : β) (hnone : m[k]? = none) :
    (m.insert k v).toList.Perm ((k, v) :: m.toList) := by
  have hnd1 := cntExtTreeMap_toList_nodup (m.insert k v)
  have hnd_m := cntExtTreeMap_toList_nodup m
  have hnotin : (k, v) ∉ m.toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, hnone]; intro h; cases h
  have hnd2 : ((k, v) :: m.toList).Nodup := List.nodup_cons.mpr ⟨hnotin, hnd_m⟩
  apply cntPerm_of_nodup_iff hnd1 hnd2
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
    List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  constructor
  · intro hk'
    by_cases heq : k = k'
    · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq] at hk'
      subst hk'; exact Or.inl rfl
    · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp only [hc, ↓reduceIte] at hk'; exact Or.inr hk'
  · rintro (heq | hmem)
    · cases heq; simp [Std.ReflCmp.compare_self]
    · by_cases heq : k = k'
      · subst heq; rw [hnone] at hmem; cases hmem
      · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
        simp only [hc, ↓reduceIte]; exact hmem

private theorem osf_extTreeMap_insert_some_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v_old : β} (v_new : β) (_hsome : m[k]? = some v_old) :
    (m.insert k v_new).toList.Perm ((k, v_new) :: (m.erase k).toList) := by
  have hnd1 := cntExtTreeMap_toList_nodup (m.insert k v_new)
  have hnd_er := cntExtTreeMap_toList_nodup (m.erase k)
  have hnotin : (k, v_new) ∉ (m.erase k).toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]; simp
  have hnd2 : ((k, v_new) :: (m.erase k).toList).Nodup := List.nodup_cons.mpr ⟨hnotin, hnd_er⟩
  apply cntPerm_of_nodup_iff hnd1 hnd2
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
    List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro hk'
    by_cases heq : k = k'
    · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq] at hk'
      subst hk'; exact Or.inl rfl
    · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp only [hc, ↓reduceIte] at hk'
      exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, heq, hk'])
  · rintro (heq | hmem)
    · cases heq; simp [Std.ReflCmp.compare_self]
    · by_cases heq : k = k'
      · subst heq; simp at hmem
      · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
        simp only [hc, ↓reduceIte]
        simp only [Std.LawfulEqCmp.compare_eq_iff_eq, heq, ↓reduceIte] at hmem
        exact hmem

private theorem osf_bigSepL_perm {GF : BundledGFunctors} {α : Type _}
    {xs ys : List α} (h : xs.Perm ys) (Φ : α → IProp GF) :
    iprop([∗list] x ∈ xs, Φ x) ⊣⊢@{IProp GF} iprop([∗list] y ∈ ys, Φ y) :=
  BigSepL.bigSepL_perm h

/-- Pure runtime stack-frame compatibility preserving `localPlace` across MiniRust steps
    that leave `fr.func` and `fr.locals.get ⟨mkName x⟩` unchanged (or extend `fr.locals`). -/
def FramePreservesLocal {T : Type} [Target T] (fr fr' : StackFrame (BasicMem T)) (x : LocalId) : Prop :=
  fr'.func = fr.func ∧ fr'.locals.get ⟨mkName x⟩ = fr.locals.get ⟨mkName x⟩

theorem localPlace_of_framePreservesLocal {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    {fr fr' : StackFrame (BasicMem T)} {x : LocalId} {id : AllocId} {ba : Int}
    {ty : _root_.MiniRust.Ty} {sz : Size} {al : Align} (hp : FramePreservesLocal fr fr' x) :
    localPlace T fr x id ba ty sz al ⊢@{IProp GF} localPlace T fr' x id ba ty sz al := by
  unfold localPlace
  rw [hp.1, hp.2]

theorem localPlace_of_framePreservesLocal_iff {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    {fr fr' : StackFrame (BasicMem T)} {x : LocalId} {id : AllocId} {ba : Int}
    {ty : _root_.MiniRust.Ty} {sz : Size} {al : Align} (hp : FramePreservesLocal fr fr' x) :
    localPlace T fr x id ba ty sz al ⊣⊢@{IProp GF} localPlace T fr' x id ba ty sz al :=
  ⟨localPlace_of_framePreservesLocal hp, localPlace_of_framePreservesLocal ⟨hp.1.symm, hp.2.symm⟩⟩

/-- Navigate an `LLBCVal` along a 1-hole `SymValCtx` path to extract the subvalue at `.hole`. -/
def symValCtxLLBC? : SymValCtx → LLBCVal → Option LLBCVal
  | .hole, v => some v
  | .tuple pre C _, .tuple vs => (vs[pre.length]?).bind (symValCtxLLBC? C)
  | .variant _ _ disc pre C _, .variant disc' vs =>
    if disc == disc' then (vs[pre.length]?).bind (symValCtxLLBC? C) else none
  | .array _ pre C _, .array vs => (vs[pre.length]?).bind (symValCtxLLBC? C)
  | .slice _ pre C _, .slice vs => (vs[pre.length]?).bind (symValCtxLLBC? C)
  | .box C, .box _ inner => symValCtxLLBC? C inner
  | .borrowMut _ C, .borrowMut _ inner => symValCtxLLBC? C inner
  | .loanShr _ C, .loanShr _ snap => symValCtxLLBC? C snap
  | _, _ => none

@[simp] theorem symValCtxLLBC?_hole (v : LLBCVal) : symValCtxLLBC? .hole v = some v := rfl

/-- Extract the runtime `LLBCVal` stored at `h : SymHole` from pure valuation maps `(llbcLoc, llbcAnon)`. -/
def holeLLBCVal? (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal) :
    SymHole → Option LLBCVal
  | .localHole x C => symValCtxLLBC? C (llbcLoc x)
  | .anonHole u C => symValCtxLLBC? C (llbcAnon u)

@[simp] theorem holeLLBCVal?_local_hole (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (x : LocalId) :
    holeLLBCVal? llbcLoc llbcAnon (.localHole x .hole) = some (llbcLoc x) := rfl

@[simp] theorem holeLLBCVal?_anon_hole (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (u : LLBC.Unnamed) :
    holeLLBCVal? llbcLoc llbcAnon (.anonHole u .hole) = some (llbcAnon u) := rfl

private theorem list_getElem?_append_cons {α : Type} (l₁ l₂ : List α) (x : α) (n : Nat)
    (hn : l₁.length = n) : (l₁ ++ x :: l₂)[n]? = some x := by
  subst hn; simp

theorem symValCtxLLBC?_of_ownValCtxShape {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal}
    {repl : LLBCVal → LLBCVal} (h : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl) :
    symValCtxLLBC? C v_llbc = some v_sub ∧ ∀ u, symValCtxLLBC? C (repl u) = some u := by
  induction h with
  | hole _ _ => exact ⟨rfl, fun _ => rfl⟩
  | pattern _ _ _ ih => exact ih
  | @tuple pre _ _ _ _ _ vs_pre v_mid vs_post _ _ _ _ _ hvs_pre _ _ ih =>
    exact ⟨by dsimp only [symValCtxLLBC?]; rw [list_getElem?_append_cons vs_pre vs_post _ pre.length hvs_pre, Option.bind_some]; exact ih.1,
      fun u => by dsimp only [symValCtxLLBC?]; rw [list_getElem?_append_cons vs_pre vs_post _ pre.length hvs_pre, Option.bind_some]; exact ih.2 u⟩
  | @struct _ _ _ _ _ pre _ _ _ _ _ vs_pre v_mid vs_post _ _ _ _ _ _ hvs_pre _ _ ih =>
    exact ⟨by dsimp only [symValCtxLLBC?]; rw [list_getElem?_append_cons vs_pre vs_post _ pre.length hvs_pre, Option.bind_some]; exact ih.1,
      fun u => by dsimp only [symValCtxLLBC?]; rw [list_getElem?_append_cons vs_pre vs_post _ pre.length hvs_pre, Option.bind_some]; exact ih.2 u⟩
  | @variant _ _ _ _ _ _ _ pre _ _ _ _ _ vs_pre v_mid vs_post _ _ _ _ _ _ hvs_pre _ _ ih =>
    exact ⟨by dsimp only [symValCtxLLBC?]; simp only [beq_self_eq_true, ↓reduceIte]; rw [list_getElem?_append_cons vs_pre vs_post _ pre.length hvs_pre, Option.bind_some]; exact ih.1,
      fun u => by dsimp only [symValCtxLLBC?]; simp only [beq_self_eq_true, ↓reduceIte]; rw [list_getElem?_append_cons vs_pre vs_post _ pre.length hvs_pre, Option.bind_some]; exact ih.2 u⟩
  | @array _ _ pre _ _ vs_pre v_mid vs_post _ _ _ hvs_pre _ _ ih =>
    exact ⟨by dsimp only [symValCtxLLBC?]; rw [list_getElem?_append_cons vs_pre vs_post _ pre.length hvs_pre, Option.bind_some]; exact ih.1,
      fun u => by dsimp only [symValCtxLLBC?]; rw [list_getElem?_append_cons vs_pre vs_post _ pre.length hvs_pre, Option.bind_some]; exact ih.2 u⟩
  | @slice _ _ pre _ _ vs_pre v_mid vs_post _ _ _ hvs_pre _ _ ih =>
    exact ⟨by dsimp only [symValCtxLLBC?]; rw [list_getElem?_append_cons vs_pre vs_post _ pre.length hvs_pre, Option.bind_some]; exact ih.1,
      fun u => by dsimp only [symValCtxLLBC?]; rw [list_getElem?_append_cons vs_pre vs_post _ pre.length hvs_pre, Option.bind_some]; exact ih.2 u⟩
  | box _ ih | borrowMut _ _ ih | loanShrUnpinned _ _ ih =>
    simpa only [symValCtxLLBC?] using ih

theorem mem_boxDerefPtrPlacesInVal_plug (C : SymValCtx) (v : SymVal) (bp : SymPlace) :
    bp ∈ boxDerefPtrPlacesInVal v → bp ∈ boxDerefPtrPlacesInVal (C.plug v) := by
  intro hmem
  induction C with
  | hole => exact hmem
  | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
    simp only [SymValCtx.plug, boxDerefPtrPlacesInVal, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    exact ⟨C.plug v, by simp, ih⟩
  | box C ih | borrowMut _ C ih | loanShr _ C ih =>
    simpa only [SymValCtx.plug, boxDerefPtrPlacesInVal] using ih

theorem SymHole.mem_allBoxDerefPtrPlaces_of_read? {Ω : SymState} {h : SymHole}
    {bp : SymPlace} {it : SymTy} (hread : h.read? Ω = some (.boxDerefPtr bp it)) :
    bp ∈ Ω.allBoxDerefPtrPlaces := by
  have hsing : bp ∈ boxDerefPtrPlacesInVal (.boxDerefPtr bp it) := by simp [boxDerefPtrPlacesInVal]
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hread
    cases hx : Ω.getLocal? x <;> simp only [hx] at hread <;> try contradiction
    rename_i slot; cases slot <;> simp only at hread <;> try contradiction
    rename_i v_root
    rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    have hmem_l : (x, LocalSlot.live (C.plug (.boxDerefPtr bp it))) ∈ Ω.locals.toList :=
      (Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx
    simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap]
    exact Or.inl ⟨(x, .live (C.plug (.boxDerefPtr bp it))), hmem_l, mem_boxDerefPtrPlacesInVal_plug C _ bp hsing⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hread
    cases hu : Ω.getAnon? u <;> simp only [hu] at hread <;> try contradiction
    rename_i v_root
    rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    have hmem_a : (u, C.plug (.boxDerefPtr bp it)) ∈ Ω.anons.toList :=
      (Ω.getAnon?_eq_some_iff_mem_toList u _).mp hu
    simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨(u, C.plug (.boxDerefPtr bp it)), hmem_a, mem_boxDerefPtrPlacesInVal_plug C _ bp hsing⟩

end ExtTreeMapAndFrameHelpers

/-! ## Section 2: `DropGlueRootSlot` Optional Local-`1` Override (`RV3-P1-2`) -/

section DropGlueRootSlotSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Configuration for `DropGlueRootSlot` overriding local `1` in `<Ty as Destruct>::drop_glue(*mut Ty)`
    (`M65`): pairs MiniRust's raw pointer local `1` (`(.Ptr (.Raw ptrMk))`, `.rawPtr p_target.ptr`)
    with `(L ptrLoan ↦addr p_target)` and the target place's `H_ty` ownership. -/
structure DropGlueRootSlotCfg (env : HiTypeEnv T GF Eff pc) where
  ptrLoan    : LLBC.Loan
  innerSymTy : SymTy
  H_ty       : HiTyRel T GF Eff pc
  ptrMk      : PointerMetaKind
  rawPtrPty  : PolyTyId
  rawPtrRty  : ResolvedTy
  hres_ptr   : env.hκ.toInstCtx.resolvePoly? rawPtrPty false 64 = .ok rawPtrRty
  hraw_ty    : rawPtrRty.ty = .Ptr (.Raw ptrMk)
  p_target   : MrPlace
  hdeinit    : ∀ γt, H_ty.semInterp.ownPlace γt p_target .bot ⊢@{IProp GF} H_ty.deinitPlace p_target

/-- Default `hdeinit` builder for any sized `HiTyRel` whose `deinitPlace` is `live_place_pts_uninit`. -/
theorem dropGlueRootSlotCfg_hdeinit_sized (H : HiTyRel T GF Eff pc) (p : MrPlace)
    (hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hdef : H.deinitPlace p = live_place_pts_uninit T pc.env p (.own 1) H.semInterp.resolvedTy.ty) :
    ∀ γt, H.semInterp.ownPlace γt p .bot ⊢@{IProp GF} H.deinitPlace p := by
  intro γt
  rw [hdef]
  exact (H.semInterp.ownPlace_bot γt p hsized).1

/-- Resource invariant for local `1` when `dropRoot? = some cfg` in `drop_glue` (`M65`):
    - Physical local `1` holds `localPlace` at `.Ptr (.Raw cfg.ptrMk)` and `locOwn γf (.alloc id₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr)`.
    - Symbolic slot `.live (.borrowMut ℓ v_in)` pins `ℓ = cfg.ptrLoan`, `(L cfg.ptrLoan ↦addr cfg.p_target)`,
      and `∃ v_in_llbc, cfg.H_ty.semInterp.ownPlace γt cfg.p_target v_in_llbc ∗ OwnValLoanFrac ... v_in cfg.innerSymTy v_in_llbc`.
    - `.dead _` / `.live (.bot _)` hold `(L cfg.ptrLoan ↦addr cfg.p_target) ∗ cfg.H_ty.deinitPlace cfg.p_target`. -/
noncomputable def DropGlueRootSlot (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (F_1 : BorShrFracMap)
    (cfg : DropGlueRootSlotCfg env) (slot : LocalSlot) : IProp GF :=
  iprop(
    (∃ (id₁ : AllocId) (ba₁ : Address) (sz₁ : Size) (al₁ : Align) (rty₁ : ResolvedTy),
      ⌜env.hκ.toInstCtx.resolvePoly? cfg.rawPtrPty false 64 = .ok rty₁ ∧
        rty₁.ty.layout? T = some (.Sized sz₁ al₁) ∧ rty₁.ty = .Ptr (.Raw cfg.ptrMk) ∧
        0 < ba₁ ∧ al₁.isAligned ba₁ = true ∧
        SpecInt.inBounds (ba₁ + sz₁.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
      localPlace T fr 1 id₁ ba₁ rty₁.ty sz₁ al₁ ∗
      locOwn (GF := GF) γf (.alloc id₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr)) ∗
    (L cfg.ptrLoan ↦addr cfg.p_target) ∗
    match slot with
    | .live (.borrowMut ℓ v_in) =>
      iprop(⌜ℓ = cfg.ptrLoan⌝ ∗
        ∃ v_in_llbc : LLBCVal,
          cfg.H_ty.semInterp.ownPlace γt cfg.p_target v_in_llbc ∗
          OwnValLoanFrac env L Γ Γ_symB S γt F_1.atInner v_in cfg.innerSymTy v_in_llbc)
    | .live (.bot _) => cfg.H_ty.deinitPlace cfg.p_target
    | .dead _ => cfg.H_ty.deinitPlace cfg.p_target
    | _ => iprop(⌜False⌝))

theorem DropGlueRootSlot_live_borrowMut_iff (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (F_1 : BorShrFracMap)
    (cfg : DropGlueRootSlotCfg env) (ℓ : LLBC.Loan) (v_in : SymVal) :
    DropGlueRootSlot env L Γ Γ_symB S γt γf fr F_1 cfg (.live (.borrowMut ℓ v_in)) ⊣⊢@{IProp GF}
      (∃ (id₁ : AllocId) (ba₁ : Address) (sz₁ : Size) (al₁ : Align) (rty₁ : ResolvedTy),
        ⌜env.hκ.toInstCtx.resolvePoly? cfg.rawPtrPty false 64 = .ok rty₁ ∧
          rty₁.ty.layout? T = some (.Sized sz₁ al₁) ∧ rty₁.ty = .Ptr (.Raw cfg.ptrMk) ∧
          0 < ba₁ ∧ al₁.isAligned ba₁ = true ∧
          SpecInt.inBounds (ba₁ + sz₁.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        localPlace T fr 1 id₁ ba₁ rty₁.ty sz₁ al₁ ∗
        locOwn (GF := GF) γf (.alloc id₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr)) ∗
      (L cfg.ptrLoan ↦addr cfg.p_target) ∗
      ⌜ℓ = cfg.ptrLoan⌝ ∗
      (∃ v_in_llbc : LLBCVal,
        cfg.H_ty.semInterp.ownPlace γt cfg.p_target v_in_llbc ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F_1.atInner v_in cfg.innerSymTy v_in_llbc) := by
  unfold DropGlueRootSlot; exact .rfl

/-- Construct `DropGlueRootSlot` at `drop_glue` entry (`InitSymDropGlue`: `.live (.borrowMut cfg.ptrLoan v_in)`). -/
theorem DropGlueRootSlot_of_init (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (F_1 : BorShrFracMap)
    (cfg : DropGlueRootSlotCfg env) (v_in : SymVal)
    {id₁ : AllocId} {ba₁ : Address} {sz₁ : Size} {al₁ : Align} {v_in_llbc : LLBCVal}
    (hlay₁ : cfg.rawPtrRty.ty.layout? T = some (.Sized sz₁ al₁))
    (hpos₁ : 0 < ba₁) (hal₁ : al₁.isAligned ba₁ = true)
    (hinb₁ : SpecInt.inBounds (ba₁ + sz₁.bytes) .Unsigned (Target.ptrSize T) = true) :
    localPlace T fr 1 id₁ ba₁ cfg.rawPtrRty.ty sz₁ al₁ -∗
      locOwn (GF := GF) γf (.alloc id₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr) -∗
      (L cfg.ptrLoan ↦addr cfg.p_target) -∗
      cfg.H_ty.semInterp.ownPlace γt cfg.p_target v_in_llbc -∗
      OwnValLoanFrac env L Γ Γ_symB S γt F_1.atInner v_in cfg.innerSymTy v_in_llbc -∗
      DropGlueRootSlot env L Γ Γ_symB S γt γf fr F_1 cfg (.live (.borrowMut cfg.ptrLoan v_in)) := by
  iintro #Hloc Hown #Haddr Hin Hfrac
  iapply (DropGlueRootSlot_live_borrowMut_iff env L Γ Γ_symB S γt γf fr F_1 cfg cfg.ptrLoan v_in).mpr
  isplitl [Hown]
  · iexists id₁, ba₁, sz₁, al₁, cfg.rawPtrRty
    isplitr; · ipureintro; exact ⟨cfg.hres_ptr, hlay₁, cfg.hraw_ty, hpos₁, hal₁, hinb₁⟩
    isplitr; · iexact Hloc
    iexact Hown
  isplitr; · iexact Haddr
  isplitr; · ipureintro; rfl
  iexists v_in_llbc; iframe Hin Hfrac

/-- Extract `cfg.H_ty.deinitPlace cfg.p_target` together with physical local `1` raw-pointer resources
    at `FinalSymDropGlue` (`targetBot : .live (.borrowMut cfg.ptrLoan (.bot ty))`). -/
theorem DropGlueRootSlot_extract_final_deinit (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (F_1 : BorShrFracMap)
    (cfg : DropGlueRootSlotCfg env) (ℓ : LLBC.Loan) (ty_b : SymTy) :
    DropGlueRootSlot env L Γ Γ_symB S γt γf fr F_1 cfg (.live (.borrowMut ℓ (.bot ty_b))) ⊢@{IProp GF}
      (∃ (id₁ : AllocId) (ba₁ : Address) (sz₁ : Size) (al₁ : Align) (rty₁ : ResolvedTy),
        ⌜env.hκ.toInstCtx.resolvePoly? cfg.rawPtrPty false 64 = .ok rty₁ ∧
          rty₁.ty.layout? T = some (.Sized sz₁ al₁) ∧ rty₁.ty = .Ptr (.Raw cfg.ptrMk) ∧
          0 < ba₁ ∧ al₁.isAligned ba₁ = true ∧
          SpecInt.inBounds (ba₁ + sz₁.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        localPlace T fr 1 id₁ ba₁ rty₁.ty sz₁ al₁ ∗
        locOwn (GF := GF) γf (.alloc id₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr)) ∗
      (L cfg.ptrLoan ↦addr cfg.p_target) ∗
      ⌜ℓ = cfg.ptrLoan⌝ ∗
      cfg.H_ty.deinitPlace cfg.p_target := by
  refine (DropGlueRootSlot_live_borrowMut_iff env L Γ Γ_symB S γt γf fr F_1 cfg ℓ (.bot ty_b)).1.trans ?_
  iintro ⟨Hphys, #Haddr, %hℓ, %v_llbc, Hpl, Hfrac⟩
  icases (OwnValLoanFrac_bot_iff env L Γ Γ_symB S γt F_1.atInner ty_b cfg.innerSymTy v_llbc).mp $$ Hfrac with %hv
  subst hv
  isplitl [Hphys]; · iexact Hphys
  isplitr; · iexact Haddr
  isplitr; · ipureintro; exact hℓ
  iapply (cfg.hdeinit γt); iexact Hpl

/-- Frame `DropGlueRootSlot` across MiniRust steps preserving local `1`'s `localPlace`. -/
theorem DropGlueRootSlot_frame (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) {fr fr' : StackFrame (BasicMem T)} (F_1 : BorShrFracMap)
    (cfg : DropGlueRootSlotCfg env) (slot : LocalSlot)
    (hp : FramePreservesLocal fr fr' 1) :
    DropGlueRootSlot env L Γ Γ_symB S γt γf fr F_1 cfg slot ⊢@{IProp GF}
      DropGlueRootSlot env L Γ Γ_symB S γt γf fr' F_1 cfg slot := by
  unfold DropGlueRootSlot
  iintro ⟨⟨%id₁, %ba₁, %sz₁, %al₁, %rty₁, %hm, #Hloc, Hown⟩, #Haddr, Hrest⟩
  isplitl [Hown]
  · iexists id₁, ba₁, sz₁, al₁, rty₁
    isplitr; · ipureintro; exact hm
    isplitr; · iapply (localPlace_of_framePreservesLocal hp); iexact Hloc
    iexact Hown
  isplitr; · iexact Haddr
  iexact Hrest

theorem DropGlueRootSlot_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {F₁ F₂ : BorShrFracMap} (cfg : DropGlueRootSlotCfg env) (slot : LocalSlot)
    (hL_root : L₁ cfg.ptrLoan = L₂ cfg.ptrLoan)
    (hL : ∀ ℓ, slot.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ σ, slot.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ σ v, slot = .live v → v.containsSymB σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ σ e v, slot = .live v → v.containsSymB σ = true → Γ_symB₁.get? σ = some e →
      (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
      (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
        Γ₁.get? σ' = Γ₂.get? σ') ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
          e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ ℓ v, slot = .live v → (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) →
      S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ))
    (hF : ∀ p ℓ, F₁.get? p ℓ = F₂.get? p ℓ) :
    DropGlueRootSlot env L₁ Γ₁ Γ_symB₁ S₁ γt γf fr F₁ cfg slot ⊣⊢@{IProp GF}
      DropGlueRootSlot env L₂ Γ₂ Γ_symB₂ S₂ γt γf fr F₂ cfg slot := by
  unfold DropGlueRootSlot
  rw [hL_root]
  refine BI.sep_congr .rfl (BI.sep_congr .rfl ?_)
  cases slot with
  | dead _ => exact .rfl
  | live v =>
    cases v with
    | borrowMut ℓ v_in =>
      refine BI.sep_congr .rfl (BI.exists_congr fun v_llbc => BI.sep_congr .rfl ?_)
      exact OwnValLoanFrac_congr_ctx env γt
        (fun ℓ' hl => hL ℓ' (by simp [LocalSlot.containsLoan, SymVal.containsLoan, hl]))
        (fun σ hs => hΓ σ (by simp [LocalSlot.containsSym, SymVal.containsSym, hs]))
        (fun σ hs => hΓ_symB σ (.borrowMut ℓ v_in) rfl (by simp [SymVal.containsSymB, hs]))
        (fun σ e hs => hSymB_ext σ e (.borrowMut ℓ v_in) rfl (by simp [SymVal.containsSymB, hs]))
        (fun ℓ' ho => hS ℓ' (.borrowMut ℓ v_in) rfl
          (ho.elim (fun h => Or.inl (by simp [SymVal.containsLoanShr, h]))
            (fun h => Or.inr (by simp [SymVal.containsBorrowShrRes, h]))))
        (fun p ℓ => hF (0 :: p) ℓ)
    | bot _ => exact .rfl
    | bool _ | int _ _ | char _ | fnDef _ | tuple _ | variant _ _ _ _ | array _ _
    | slice _ _ | box _ | boxDerefPtr _ _ | loanMut _ _ | loanShr _ _
    | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ => exact .rfl

theorem DropGlueRootSlot_substLoan_rename (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (F_1 : BorShrFracMap) (cfg : DropGlueRootSlotCfg env) (slot : LocalSlot)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hptr_ne_old : cfg.ptrLoan ≠ ℓ_old) (hptr_ne_new : cfg.ptrLoan ≠ ℓ_new)
    (hfresh : slot.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ σ e v, slot = .live v → v.containsSymB σ = true →
      Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) :
    DropGlueRootSlot env L' Γ Γ_symB S γt γf fr (F_1.renameLoan ℓ_new ℓ_old) cfg
        (slot.substLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      DropGlueRootSlot env L Γ Γ_symB S γt γf fr F_1 cfg slot := by
  unfold DropGlueRootSlot
  rw [hL_ne cfg.ptrLoan hptr_ne_new]
  refine BI.sep_congr .rfl (BI.sep_congr .rfl ?_)
  cases slot with
  | dead ty => exact .rfl
  | live v =>
    cases v with
    | borrowMut ℓ v_in =>
      simp only [LocalSlot.substLoan, SymVal.substLoan]
      by_cases hℓ_eq : ℓ = cfg.ptrLoan
      · subst hℓ_eq
        simp only [beq_false_of_ne hptr_ne_old, Bool.false_eq_true, ↓reduceIte]
        have hfr_in : v_in.containsLoan ℓ_new = false := by
          simpa [LocalSlot.containsLoan, SymVal.containsLoan, beq_false_of_ne hptr_ne_new.symm] using hfresh
        have hfr_sb : ∀ σ e, v_in.containsSymB σ = true → Γ_symB.get? σ = some e →
            e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false :=
          fun σ e hs hg => hfresh_symB σ e (.borrowMut cfg.ptrLoan v_in) rfl
            (by simpa [SymVal.containsSymB] using hs) hg
        exact BI.sep_congr .rfl (BI.exists_congr fun v_llbc => BI.sep_congr .rfl
          (OwnValLoanFrac_substLoan_rename env Γ Γ_symB S γt F_1.atInner v_in cfg.innerSymTy v_llbc
            ℓ_new ℓ_old hL_new hL_ne hfr_in hfr_sb))
      · have hne_sub : (if ℓ == ℓ_old then ℓ_new else ℓ) ≠ cfg.ptrLoan := by
          split
          · exact hptr_ne_new.symm
          · exact hℓ_eq
        isplit <;> iintro ⟨%heq, _⟩
        · exact absurd heq hne_sub
        · exact absurd heq hℓ_eq
    | bot _ | bool _ | int _ _ | char _ | fnDef _ | tuple _ | variant _ _ _ _ | array _ _
    | slice _ _ | box _ | boxDerefPtr _ _ | loanMut _ _ | loanShr _ _
    | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      simp only [LocalSlot.substLoan, SymVal.substLoan]
      exact .rfl

/-- Re-entrant `LUpd1` accessor for `DropGlueRootSlot` (`x = 1`, `dropRoot? = some cfg`) (`M65`):
    opens `locOwn γf (.alloc id₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr)` via
    `lupd_loc_stack_acc_reentrant` (so MiniRust can load `.Ptr cfg.p_target.ptr` from local `1`)
    while exposing `(L cfg.ptrLoan ↦addr cfg.p_target)` and
    `∃ v_in_llbc, cfg.H_ty.semInterp.ownPlace γt cfg.p_target v_in_llbc ∗ OwnValLoanFrac ...`,
    and closes back to updated `DropGlueRootSlot`. -/
theorem lupd_dropGlueRootSlot_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (F_1 : BorShrFracMap)
    (cfg : DropGlueRootSlotCfg env) {E F : CoPset} {ℓ : LLBC.Loan} {v_in : SymVal} :
    DropGlueRootSlot env L Γ Γ_symB S γt γf fr F_1 cfg (.live (.borrowMut ℓ v_in)) ⊢@{IProp GF}
      LUpd1 env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id₁ : AllocId) (ba₁ : Address) (sz₁ : Size) (al₁ : Align) (rty₁ : ResolvedTy),
          ⌜ℓ = cfg.ptrLoan ∧
            env.hκ.toInstCtx.resolvePoly? cfg.rawPtrPty false 64 = .ok rty₁ ∧
            rty₁.ty.layout? T = some (.Sized sz₁ al₁) ∧ rty₁.ty = .Ptr (.Raw cfg.ptrMk) ∧
            0 < ba₁ ∧ al₁.isAligned ba₁ = true ∧
            SpecInt.inBounds (ba₁ + sz₁.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr 1 id₁ ba₁ rty₁.ty sz₁ al₁ ∗
          alloc_info (T := T) id₁ .Stack ba₁ sz₁ al₁ ∗
          ownValPlace env.hκ.toInstCtx γt (stackPlace id₁ ba₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr) ∗
          (L cfg.ptrLoan ↦addr cfg.p_target) ∗
          (∃ v_in_llbc : LLBCVal,
            cfg.H_ty.semInterp.ownPlace γt cfg.p_target v_in_llbc ∗
            OwnValLoanFrac env L Γ Γ_symB S γt F_1.atInner v_in cfg.innerSymTy v_in_llbc) ∗
          (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
             (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
             (fr' : StackFrame (BasicMem T)) (F_1' : BorShrFracMap)
             (v_in' : SymVal) (v_in_llbc' : LLBCVal) (E' F' : CoPset),
            ⌜L' cfg.ptrLoan = L cfg.ptrLoan ∧ FramePreservesLocal fr fr' 1⌝ -∗
            ownValPlace env.hκ.toInstCtx γt (stackPlace id₁ ba₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr) -∗
            cfg.H_ty.semInterp.ownPlace γt cfg.p_target v_in_llbc' -∗
            OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_1'.atInner v_in' cfg.innerSymTy v_in_llbc' -∗
            LUpd1 env.hκ.toInstCtx γt γf E' F'
              (DropGlueRootSlot env L' Γ' Γ_symB' S' γt γf fr' F_1' cfg
                (.live (.borrowMut cfg.ptrLoan v_in')))))) := by
  iintro Hdg
  icases (DropGlueRootSlot_live_borrowMut_iff env L Γ Γ_symB S γt γf fr F_1 cfg ℓ v_in).mp $$ Hdg with
    ⟨⟨%id₁, %ba₁, %sz₁, %al₁, %rty₁, %⟨hres, hlay, hraw, hpos, hal, hinb⟩, #Hloc, Hown⟩, #Haddr, %hℓ, Htarget⟩
  ihave Hacc := lupd_loc_stack_acc_reentrant env.hκ.toInstCtx γt γf id₁ cfg.rawPtrPty
    (.rawPtr cfg.p_target.ptr) $$ Hown
  iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [Htarget] Hacc
  iintro ⟨%ba₁', %sz₁', %al₁', %rty₁', %hmeta', #Hinfo, Hval, Hclose⟩
  icases localPlace_agree_alloc_info $$ Hloc Hinfo with %⟨hba, hsz, hal'⟩
  subst ba₁' sz₁' al₁'
  have hrty_eq : rty₁' = rty₁ := Except.ok.inj (hmeta'.1.symm.trans hres)
  subst rty₁'
  iexists id₁, ba₁, sz₁, al₁, rty₁
  isplitr; · ipureintro; exact ⟨hℓ, hres, hlay, hraw, hpos, hal, hinb⟩
  isplitr; · iexact Hloc
  isplitr; · iexact Hinfo
  isplitl [Hval]; · iexact Hval
  isplitr; · iexact Haddr
  isplitl [Htarget]; · iexact Htarget
  iintro %L' %Γ' %Γ_symB' %S' %fr' %F_1' %v_in' %v_in_llbc' %E' %F' %⟨hL_eq, hpres⟩ Hval' Hin' Hfrac'
  ihave Hcl := Hclose $$ %(.rawPtr cfg.p_target.ptr) %E' %F' Hval'
  iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [Hin' Hfrac'] Hcl
  iintro Hown'
  iapply (DropGlueRootSlot_live_borrowMut_iff env L' Γ' Γ_symB' S' γt γf fr' F_1' cfg
    cfg.ptrLoan v_in').mpr
  isplitl [Hown']
  · iexists id₁, ba₁, sz₁, al₁, rty₁
    isplitr; · ipureintro; exact ⟨hres, hlay, hraw, hpos, hal, hinb⟩
    isplitr; · iapply (localPlace_of_framePreservesLocal hpres); iexact Hloc
    iexact Hown'
  isplitr; · rw [hL_eq]; iexact Haddr
  isplitr; · ipureintro; rfl
  iexists v_in_llbc'; iframe Hin' Hfrac'

end DropGlueRootSlotSection

/-! ## Section 3: `OwnLocalSlot` & `OwnLocalSlots` (`LLBCFrame` `locOwn γf` Non-Duplication) -/

section OwnLocalSlotsSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Per-local ownership invariant (`RV1-P0-4`):
    - If `dropRoot? = some cfg` and `x = 1`: delegates to `DropGlueRootSlot`.
    - Otherwise, requires `localTy? x = some τ_x` and `localPty? x = some pty`:
      * `.live v_sym`: `∃ id ba sz al rty v_llbc`, `localPlace` + `locOwn γf (.alloc id) pty v_llbc` +
        `OwnValLoanFrac ... v_sym τ_x v_llbc` (owning `LLBCVal` in `LLBCFrame` with **zero** duplication!).
      * `.dead _` with `x = 0 ∨ x ≤ argCount`: pre-allocated stack slot (`localPlace` + `locOwn ...`).
      * `.dead _` with `x > argCount`: `⌜fr.locals.get ⟨mkName x⟩ = none⌝`. -/
noncomputable def OwnLocalSlot (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env))
    (llbcLoc : LocalId → LLBCVal) (x : LocalId) (slot : LocalSlot) : IProp GF :=
  if x = 1 ∧ dropRoot?.isSome then
    match dropRoot? with
    | some cfg => iprop(⌜llbcLoc 1 = .rawPtr cfg.p_target.ptr⌝ ∗
        DropGlueRootSlot env L Γ Γ_symB S γt γf fr (F_loc 1) cfg slot)
    | none => iprop(⌜False⌝)
  else
    match localTy? x, localPty? x with
    | some τ_x, some pty =>
      match slot with
      | .live v_sym =>
        iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          locOwn (GF := GF) γf (.alloc id) pty (llbcLoc x) ∗
          OwnValLoanFrac env L Γ Γ_symB S γt (F_loc x) v_sym τ_x (llbcLoc x))
      | .dead _ =>
        if Bool.or (x == 0) (decide (x ≤ argCount)) then
          iprop(⌜llbcLoc x = .bot⌝ ∗
            ∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
              ⌜env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
                rty.ty.layout? T = some (.Sized sz al) ∧
                0 < ba ∧ al.isAligned ba = true ∧
                SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
              localPlace T fr x id ba rty.ty sz al ∗
              locOwn (GF := GF) γf (.alloc id) pty .bot)
        else
          iprop(⌜llbcLoc x = .bot ∧ fr.locals.get ⟨mkName x⟩ = none⌝)
    | _, _ => iprop(⌜False⌝)

theorem OwnLocalSlot_dropRoot_eq (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (cfg : DropGlueRootSlotCfg env) (llbcLoc : LocalId → LLBCVal) (slot : LocalSlot) :
    OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc (some cfg) llbcLoc 1 slot =
      iprop(⌜llbcLoc 1 = .rawPtr cfg.p_target.ptr⌝ ∗
        DropGlueRootSlot env L Γ Γ_symB S γt γf fr (F_loc 1) cfg slot) := by
  simp [OwnLocalSlot]

theorem OwnLocalSlot_live_eq (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    {dropRoot? : Option (DropGlueRootSlotCfg env)} (llbcLoc : LocalId → LLBCVal)
    {x : LocalId} {τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ dropRoot? = none)
    (hty : localTy? x = some τ_x) (hpty : localPty? x = some pty) (v_sym : SymVal) :
    OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc x (.live v_sym) =
      iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
        ⌜env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          0 < ba ∧ al.isAligned ba = true ∧
          SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        localPlace T fr x id ba rty.ty sz al ∗
        locOwn (GF := GF) γf (.alloc id) pty (llbcLoc x) ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F_loc x) v_sym τ_x (llbcLoc x)) := by
  have hneg : ¬ (x = 1 ∧ dropRoot?.isSome = true) := by
    intro ⟨hx, hd⟩; rcases hndg with hne | hnone
    · exact hne hx
    · rw [hnone] at hd; cases hd
  simp only [OwnLocalSlot, ite_eq_right hneg, hty, hpty]

theorem OwnLocalSlot_dead_prealloc_eq (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    {dropRoot? : Option (DropGlueRootSlotCfg env)} (llbcLoc : LocalId → LLBCVal)
    {x : LocalId} {τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ dropRoot? = none)
    (hty : localTy? x = some τ_x) (hpty : localPty? x = some pty)
    (hskip : Bool.or (x == 0) (decide (x ≤ argCount)) = true) (τ_d : SymTy) :
    OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc x (.dead τ_d) =
      iprop(⌜llbcLoc x = .bot⌝ ∗
        ∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          locOwn (GF := GF) γf (.alloc id) pty .bot) := by
  have hneg : ¬ (x = 1 ∧ dropRoot?.isSome = true) := by
    intro ⟨hx, hd⟩; rcases hndg with hne | hnone
    · exact hne hx
    · rw [hnone] at hd; cases hd
  simp only [OwnLocalSlot, ite_eq_right hneg, hty, hpty, hskip, ↓reduceIte]

theorem OwnLocalSlot_dead_unalloc_eq (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    {dropRoot? : Option (DropGlueRootSlotCfg env)} (llbcLoc : LocalId → LLBCVal)
    {x : LocalId} {τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ dropRoot? = none)
    (hty : localTy? x = some τ_x) (hpty : localPty? x = some pty)
    (hns : Bool.or (x == 0) (decide (x ≤ argCount)) = false) (τ_d : SymTy) :
    OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc x (.dead τ_d) =
      iprop(⌜llbcLoc x = .bot ∧ fr.locals.get ⟨mkName x⟩ = none⌝) := by
  have hneg : ¬ (x = 1 ∧ dropRoot?.isSome = true) := by
    intro ⟨hx, hd⟩; rcases hndg with hne | hnone
    · exact hne hx
    · rw [hnone] at hd; cases hd
  simp only [OwnLocalSlot, ite_eq_right hneg, hty, hpty, hns, Bool.false_eq_true, ↓reduceIte]

theorem OwnLocalSlot_congr_llbc (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env))
    {llbcLoc₁ llbcLoc₂ : LocalId → LLBCVal} {x : LocalId} (slot : LocalSlot)
    (heq : llbcLoc₁ x = llbcLoc₂ x) :
    OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc₁ x slot =
      OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc₂ x slot := by
  unfold OwnLocalSlot
  by_cases hdg : x = 1 ∧ dropRoot?.isSome
  · simp only [ite_eq_left hdg]; rcases hdg with ⟨rfl, _⟩; simp [heq]
  · simp only [ite_eq_right hdg, heq]

theorem OwnLocalSlot_frame (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) {fr fr' : StackFrame (BasicMem T)}
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal)
    (x : LocalId) (slot : LocalSlot) (hp : FramePreservesLocal fr fr' x) :
    OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc x slot ⊢@{IProp GF}
      OwnLocalSlot env L Γ Γ_symB S γt γf fr' localTy? localPty? argCount F_loc dropRoot? llbcLoc x slot := by
  unfold OwnLocalSlot
  by_cases hdg : x = 1 ∧ dropRoot?.isSome
  · rw [ite_eq_left hdg, ite_eq_left hdg]
    cases dropRoot? with
    | none => exact .rfl
    | some cfg =>
      exact BI.sep_mono .rfl (DropGlueRootSlot_frame env L Γ Γ_symB S γt γf (F_loc 1) cfg slot (hdg.1 ▸ hp))
  · rw [ite_eq_right hdg, ite_eq_right hdg]
    cases localTy? x with
    | none => exact .rfl
    | some τ_x =>
      cases localPty? x with
      | none => exact .rfl
      | some pty =>
        cases slot with
        | live v_sym =>
          iintro ⟨%id, %ba, %sz, %al, %rty, %hm, #Hloc, Hown, Hfrac⟩
          iexists id, ba, sz, al, rty
          isplitr; · ipureintro; exact hm
          isplitr; · iapply (localPlace_of_framePreservesLocal hp); iexact Hloc
          iframe Hown Hfrac
        | dead _ =>
          dsimp only; split
          · iintro ⟨%hb, %id, %ba, %sz, %al, %rty, %hm, #Hloc, Hown⟩
            isplitr; · ipureintro; exact hb
            iexists id, ba, sz, al, rty
            isplitr; · ipureintro; exact hm
            isplitr; · iapply (localPlace_of_framePreservesLocal hp); iexact Hloc
            iexact Hown
          · rw [hp.2]

theorem OwnLocalSlot_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) {F₁ F₂ : LocalId → BorShrFracMap}
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal)
    (x : LocalId) (slot : LocalSlot)
    (hL_root : ∀ cfg, dropRoot? = some cfg → x = 1 → L₁ cfg.ptrLoan = L₂ cfg.ptrLoan)
    (hL : ∀ ℓ, slot.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ σ, slot.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ σ v, slot = .live v → v.containsSymB σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ σ e v, slot = .live v → v.containsSymB σ = true → Γ_symB₁.get? σ = some e →
      (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
      (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
        Γ₁.get? σ' = Γ₂.get? σ') ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
          e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ ℓ v, slot = .live v → (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) →
      S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ))
    (hF : ∀ p ℓ, (F₁ x).get? p ℓ = (F₂ x).get? p ℓ) :
    OwnLocalSlot env L₁ Γ₁ Γ_symB₁ S₁ γt γf fr localTy? localPty? argCount F₁ dropRoot? llbcLoc x slot ⊣⊢@{IProp GF}
      OwnLocalSlot env L₂ Γ₂ Γ_symB₂ S₂ γt γf fr localTy? localPty? argCount F₂ dropRoot? llbcLoc x slot := by
  unfold OwnLocalSlot
  by_cases hdg : x = 1 ∧ dropRoot?.isSome
  · simp only [ite_eq_left hdg]
    cases hdr : dropRoot? with
    | none => simp [hdr] at hdg
    | some cfg =>
      have hx1 : x = 1 := hdg.1; subst hx1
      exact BI.sep_congr .rfl (DropGlueRootSlot_congr_ctx env γt γf fr cfg slot (hL_root cfg hdr rfl)
        hL hΓ hΓ_symB hSymB_ext hS hF)
  · simp only [ite_eq_right hdg]
    cases localTy? x with
    | none => exact .rfl
    | some τ_x =>
      cases localPty? x with
      | none => exact .rfl
      | some pty =>
        cases slot with
        | dead _ => exact .rfl
        | live v =>
          refine BI.exists_congr fun id => BI.exists_congr fun ba => BI.exists_congr fun sz =>
            BI.exists_congr fun al => BI.exists_congr fun rty =>
            BI.sep_congr .rfl (BI.sep_congr .rfl (BI.sep_congr .rfl ?_))
          exact OwnValLoanFrac_congr_ctx env γt
            (fun ℓ hl => hL ℓ (by simp [LocalSlot.containsLoan, hl]))
            (fun σ hs => hΓ σ (by simp [LocalSlot.containsSym, hs]))
            (fun σ hs => hΓ_symB σ v rfl hs)
            (fun σ e hs => hSymB_ext σ e v rfl hs)
            (fun ℓ ho => hS ℓ v rfl ho) hF

theorem OwnLocalSlot_substLoan_rename (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal)
    (x : LocalId) (slot : LocalSlot) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hptr_ne : ∀ cfg, dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new)
    (hfresh : slot.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ σ e v, slot = .live v → v.containsSymB σ = true →
      Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) :
    OwnLocalSlot env L' Γ Γ_symB S γt γf fr localTy? localPty? argCount
        (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) dropRoot? llbcLoc x (slot.substLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc x slot := by
  unfold OwnLocalSlot
  by_cases hdg : x = 1 ∧ dropRoot?.isSome
  · simp only [ite_eq_left hdg]
    cases hdr : dropRoot? with
    | none => simp [hdr] at hdg
    | some cfg =>
      obtain ⟨hne1, hne2⟩ := hptr_ne cfg hdr
      have hx1 : x = 1 := hdg.1; subst hx1
      exact BI.sep_congr .rfl (DropGlueRootSlot_substLoan_rename env Γ Γ_symB S γt γf fr (F_loc 1) cfg slot
        ℓ_new ℓ_old hL_new hL_ne hne1 hne2 hfresh hfresh_symB)
  · simp only [ite_eq_right hdg]
    cases localTy? x with
    | none => exact .rfl
    | some τ_x =>
      cases localPty? x with
      | none => exact .rfl
      | some pty =>
        cases slot with
        | dead _ => exact .rfl
        | live v =>
          simp only [LocalSlot.substLoan]
          refine BI.exists_congr fun id => BI.exists_congr fun ba => BI.exists_congr fun sz =>
            BI.exists_congr fun al => BI.exists_congr fun rty =>
            BI.sep_congr .rfl (BI.sep_congr .rfl (BI.sep_congr .rfl ?_))
          exact OwnValLoanFrac_substLoan_rename env Γ Γ_symB S γt (F_loc x) v _ (llbcLoc x)
            ℓ_new ℓ_old hL_new hL_ne
            (by simpa [LocalSlot.containsLoan] using hfresh)
            (fun σ e hs => hfresh_symB σ e v rfl hs)

/-- Whole-frame local slot invariant `[∗list] p ∈ Ω.locals.toList, OwnLocalSlot ... llbcLoc p.1 p.2`. -/
noncomputable def OwnLocalSlots (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal)
    (Ω : SymState) : IProp GF :=
  iprop([∗list] p ∈ Ω.locals.toList,
    OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc p.1 p.2)

theorem OwnLocalSlots_empty (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc
        { locals := ∅, anons := ∅, staticLoans := ∅, abs := [] } ⊣⊢@{IProp GF} iprop(emp) := by
  unfold OwnLocalSlots; rw [cntExtTreeMap_empty_toList]; exact BigSepL.bigSepL_nil

theorem OwnLocalSlots_insert_none (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal)
    (Ω : SymState) {x : LocalId} (slot : LocalSlot) (hnone : Ω.getLocal? x = none) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc
        (Ω.setLocal x slot) ⊣⊢@{IProp GF}
      OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc x slot ∗
        OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω := by
  unfold OwnLocalSlots
  exact (osf_bigSepL_perm (osf_extTreeMap_insert_none_perm Ω.locals slot hnone) _).trans BigSepL.bigSepL_cons

theorem OwnLocalSlots_focus (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal)
    (Ω : SymState) {x : LocalId} {slot : LocalSlot} (hsome : Ω.getLocal? x = some slot) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊣⊢@{IProp GF}
      OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc x slot ∗
        (iprop([∗list] p ∈ (Ω.locals.erase x).toList,
          OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc p.1 p.2)) := by
  unfold OwnLocalSlots
  exact (osf_bigSepL_perm (osf_extTreeMap_erase_cons_perm Ω.locals hsome) _).trans BigSepL.bigSepL_cons

theorem OwnLocalSlots_update_of_erased (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal)
    (Ω : SymState) {x : LocalId} {slot_old : LocalSlot} (slot_new : LocalSlot)
    (hsome : Ω.getLocal? x = some slot_old) :
    OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc x slot_new ∗
      (iprop([∗list] p ∈ (Ω.locals.erase x).toList,
        OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc p.1 p.2)) ⊣⊢@{IProp GF}
      OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc
        (Ω.setLocal x slot_new) := by
  unfold OwnLocalSlots; dsimp only [SymState.setLocal]
  have hperm := osf_extTreeMap_insert_some_perm Ω.locals slot_new hsome
  isplit
  · iintro ⟨Hx, Hrest⟩; iapply (osf_bigSepL_perm hperm _).mpr; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hx Hrest
  · iintro H; ihave H' := (osf_bigSepL_perm hperm _).mp $$ H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H' with ⟨Hx, Hrest⟩; iframe Hx Hrest

private theorem erased_locals_congr_llbc (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal)
    (Ω : SymState) (x : LocalId) (v_llbc' : LLBCVal) :
    iprop([∗list] p ∈ (Ω.locals.erase x).toList,
        OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc p.1 p.2) ⊢@{IProp GF}
      iprop([∗list] p ∈ (Ω.locals.erase x).toList,
        OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot?
          (fun y => if y = x then v_llbc' else llbcLoc y) p.1 p.2) := by
  apply BigSepL.bigSepL_mono
  intro _ ⟨y, s⟩ hmem
  have hmem' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
  rw [Std.ExtTreeMap.getElem?_erase] at hmem'
  by_cases hyx : y = x
  · subst hyx; simp at hmem'
  · rw [OwnLocalSlot_congr_llbc env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot?
      (llbcLoc₂ := fun z => if z = x then v_llbc' else llbcLoc z) s (by simp [hyx])]

theorem OwnLocalSlots_update (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal)
    (Ω : SymState) {x : LocalId} {slot : LocalSlot} (hsome : Ω.getLocal? x = some slot) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
      OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc x slot ∗
      (∀ (slot' : LocalSlot) (v_llbc' : LLBCVal),
        OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot?
          (fun y => if y = x then v_llbc' else llbcLoc y) x slot' -∗
        OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot?
          (fun y => if y = x then v_llbc' else llbcLoc y) (Ω.setLocal x slot')) := by
  refine (OwnLocalSlots_focus env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot?
    llbcLoc Ω hsome).1.trans ?_
  iintro ⟨Hx, Hrest⟩
  isplitl [Hx]; · iexact Hx
  iintro %slot' %v_llbc' Hx'
  ihave Hrest' := erased_locals_congr_llbc env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
    F_loc dropRoot? llbcLoc Ω x v_llbc' $$ Hrest
  iapply (OwnLocalSlots_update_of_erased env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
    F_loc dropRoot? (fun y => if y = x then v_llbc' else llbcLoc y) Ω slot' hsome).1
  iframe Hx' Hrest'

theorem OwnLocalSlots_frame_at (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) {fr fr' : StackFrame (BasicMem T)}
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal) (Ω : SymState)
    (hp : ∀ y s, Ω.getLocal? y = some s → FramePreservesLocal fr fr' y) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
      OwnLocalSlots env L Γ Γ_symB S γt γf fr' localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω := by
  unfold OwnLocalSlots; apply BigSepL.bigSepL_mono; intro _ ⟨y, s⟩ hmem
  exact OwnLocalSlot_frame env L Γ Γ_symB S γt γf localTy? localPty? argCount F_loc dropRoot? llbcLoc y s
    (hp y s ((Ω.getLocal?_eq_some_iff_mem_toList y s).mpr (List.mem_of_getElem? hmem)))

theorem OwnLocalSlots_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) {F₁ F₂ : LocalId → BorShrFracMap}
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal) (Ω : SymState)
    (hL_root : ∀ cfg, dropRoot? = some cfg → L₁ cfg.ptrLoan = L₂ cfg.ptrLoan)
    (hL : ∀ x s, Ω.getLocal? x = some s → ∀ ℓ, s.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ x s, Ω.getLocal? x = some s → ∀ σ, s.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ x v, Ω.getLocal? x = some (.live v) →
      ∀ σ, v.containsSymB σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ x v, Ω.getLocal? x = some (.live v) →
      ∀ σ e, v.containsSymB σ = true → Γ_symB₁.get? σ = some e →
        (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
        (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
          Γ₁.get? σ' = Γ₂.get? σ') ∧
        (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
            e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
          S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ x v, Ω.getLocal? x = some (.live v) →
      ∀ ℓ, (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ))
    (hF : ∀ x, (Ω.getLocal? x).isSome → ∀ p ℓ, (F₁ x).get? p ℓ = (F₂ x).get? p ℓ) :
    OwnLocalSlots env L₁ Γ₁ Γ_symB₁ S₁ γt γf fr localTy? localPty? argCount F₁ dropRoot? llbcLoc Ω ⊣⊢@{IProp GF}
      OwnLocalSlots env L₂ Γ₂ Γ_symB₂ S₂ γt γf fr localTy? localPty? argCount F₂ dropRoot? llbcLoc Ω := by
  unfold OwnLocalSlots; constructor <;> apply BigSepL.bigSepL_mono <;> intro _ ⟨x, s⟩ hmem <;>
    have hx := (Ω.getLocal?_eq_some_iff_mem_toList x s).mpr (List.mem_of_getElem? hmem)
  · exact (OwnLocalSlot_congr_ctx env γt γf fr localTy? localPty? argCount dropRoot? llbcLoc x s
      (fun cfg hcfg _ => hL_root cfg hcfg) (hL x s hx) (hΓ x s hx)
      (fun σ v hv => hΓ_symB x v (hv ▸ hx) σ) (fun σ e v hv => hSymB_ext x v (hv ▸ hx) σ e)
      (fun ℓ v hv => hS x v (hv ▸ hx) ℓ) (hF x (by simp [hx]))).1
  · exact (OwnLocalSlot_congr_ctx env γt γf fr localTy? localPty? argCount dropRoot? llbcLoc x s
      (fun cfg hcfg _ => hL_root cfg hcfg) (hL x s hx) (hΓ x s hx)
      (fun σ v hv => hΓ_symB x v (hv ▸ hx) σ) (fun σ e v hv => hSymB_ext x v (hv ▸ hx) σ e)
      (fun ℓ v hv => hS x v (hv ▸ hx) ℓ) (hF x (by simp [hx]))).2

theorem OwnLocalSlots_substLoan_rename (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal) (Ω : SymState)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hptr_ne : ∀ cfg, dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new)
    (hfresh : ∀ x s, Ω.getLocal? x = some s → s.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ x v, Ω.getLocal? x = some (.live v) →
      ∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e →
        e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) :
    OwnLocalSlots env L' Γ Γ_symB S γt γf fr localTy? localPty? argCount
        (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) dropRoot? llbcLoc (Ω.substLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω := by
  unfold OwnLocalSlots; simp only [SymState.substLoan]
  refine (osf_bigSepL_perm (cntExtTreeMap_map_toList_perm Ω.locals (LocalSlot.substLoan ℓ_new ℓ_old)) _).trans ?_
  rw [BigSepL.bigSepL_map]
  constructor <;> apply BigSepL.bigSepL_mono <;> intro _ ⟨x, s⟩ hmem <;>
    have hx := (Ω.getLocal?_eq_some_iff_mem_toList x s).mpr (List.mem_of_getElem? hmem)
  · exact (OwnLocalSlot_substLoan_rename env Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc
      dropRoot? llbcLoc x s ℓ_new ℓ_old hL_new hL_ne hptr_ne (hfresh x s hx)
      (fun σ e v hv => hfresh_symB x v (hv ▸ hx) σ e)).1
  · exact (OwnLocalSlot_substLoan_rename env Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc
      dropRoot? llbcLoc x s ℓ_new ℓ_old hL_new hL_ne hptr_ne (hfresh x s hx)
      (fun σ e v hv => hfresh_symB x v (hv ▸ hx) σ e)).2

/-- `StorageLive x` for skipped pre-allocated locals (`x = 0 ∨ x ≤ argCount`), consuming
    `localPlace` + `locOwn ... .bot` when `llbcLoc x = .bot`. -/
theorem OwnLocalSlot_storageLive_skip_of_bot (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) {localTy? : LocalId → Option SymTy}
    {localPty? : LocalId → Option PolyTyId} {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    {dropRoot? : Option (DropGlueRootSlotCfg env)} (llbcLoc : LocalId → LLBCVal)
    {x : LocalId} {τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ dropRoot? = none)
    (hty : localTy? x = some τ_x) (hpty : localPty? x = some pty)
    (hbot : llbcLoc x = .bot)
    {id : AllocId} {ba : Address} {sz : Size} {al : Align} {rty : ResolvedTy}
    (hres : env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hpos : 0 < ba) (hal : al.isAligned ba = true)
    (hinb : SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true) :
    localPlace T fr x id ba rty.ty sz al -∗
      locOwn (GF := GF) γf (.alloc id) pty .bot -∗
      OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc
        x (.live (.bot τ_x)) := by
  iintro #Hloc Hown
  rw [OwnLocalSlot_live_eq env L Γ Γ_symB S γt γf fr argCount F_loc llbcLoc hndg hty hpty (.bot τ_x), hbot]
  iexists id, ba, sz, al, rty
  isplitr; · ipureintro; exact ⟨hres, hlay, hpos, hal, hinb⟩
  isplitr; · iexact Hloc
  isplitl [Hown]; · iexact Hown
  iapply OwnValLoanFrac_bot_zero_res; itrivial

/-- `StorageLive x` for skipped pre-allocated locals (`x = 0 ∨ x ≤ argCount`):
    0-step transition from `.dead τ_d` (whose `locOwn` is already pinned to `.bot`)
    to `.live (.bot τ_x)`. -/
theorem OwnLocalSlots_storageLive_skip (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T))
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    {dropRoot? : Option (DropGlueRootSlotCfg env)} (llbcLoc : LocalId → LLBCVal)
    {Ω : SymState} {x : LocalId} {τ_d τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ dropRoot? = none)
    (hget : Ω.getLocal? x = some (.dead τ_d))
    (hty : localTy? x = some τ_x) (hpty : localPty? x = some pty)
    (hskip : Bool.or (x == 0) (decide (x ≤ argCount)) = true) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
      OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc
        (Ω.storageLive x τ_x) := by
  iintro Hlocs
  icases (OwnLocalSlots_focus env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot?
    llbcLoc Ω hget).mp $$ Hlocs with ⟨Hx, Hrest⟩
  rw [OwnLocalSlot_dead_prealloc_eq env L Γ Γ_symB S γt γf fr F_loc llbcLoc hndg hty hpty hskip τ_d]
  icases Hx with ⟨%hbot, %id, %ba, %sz, %al, %rty, %⟨hres, hlay, hpos, hal, hinb⟩, #Hloc, Hown⟩
  dsimp only [SymState.storageLive]
  iapply (OwnLocalSlots_update_of_erased env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
    F_loc dropRoot? llbcLoc Ω (.live (.bot τ_x)) hget).1
  isplitr [Hrest]
  · iapply (OwnLocalSlot_storageLive_skip_of_bot env L Γ Γ_symB S γt γf fr F_loc llbcLoc
      hndg hty hpty hbot hres hlay hpos hal hinb) $$ Hloc Hown
  · iexact Hrest

/-- `StorageLive x` for fresh unallocated user locals (`x > argCount`), transitioning from `.dead τ_d`
    with `⌜llbcLoc x = .bot ∧ fr.locals.get ⟨mkName x⟩ = none⌝` to `.live (.bot τ_x)` given
    `localPlace` and `locOwn ... .bot`. -/
theorem OwnLocalSlots_storageLive_fresh (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    {fr fr' : StackFrame (BasicMem T)}
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    {dropRoot? : Option (DropGlueRootSlotCfg env)} (llbcLoc : LocalId → LLBCVal)
    {Ω : SymState} {x : LocalId} {τ_d τ_x : SymTy} {pty : PolyTyId}
    {id : AllocId} {ba : Address} {sz : Size} {al : Align} {rty : ResolvedTy}
    (hndg : x ≠ 1 ∨ dropRoot? = none)
    (hget : Ω.getLocal? x = some (.dead τ_d))
    (hty : localTy? x = some τ_x) (hpty : localPty? x = some pty)
    (hns : Bool.or (x == 0) (decide (x ≤ argCount)) = false)
    (hres : env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hpos : 0 < ba) (hal : al.isAligned ba = true)
    (hinb : SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true)
    (hpres : ∀ y, y ≠ x → FramePreservesLocal fr fr' y) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω -∗
      localPlace T fr' x id ba rty.ty sz al -∗
      locOwn (GF := GF) γf (.alloc id) pty .bot -∗
      OwnLocalSlots env L Γ Γ_symB S γt γf fr' localTy? localPty? argCount F_loc dropRoot? llbcLoc
        (Ω.storageLive x τ_x) := by
  iintro Hlocs #Hloc' Hown
  icases (OwnLocalSlots_focus env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot?
    llbcLoc Ω hget).mp $$ Hlocs with ⟨Hx, Hrest⟩
  rw [OwnLocalSlot_dead_unalloc_eq env L Γ Γ_symB S γt γf fr F_loc llbcLoc hndg hty hpty hns τ_d]
  icases Hx with %⟨hbot, _⟩
  have hrest' : (iprop([∗list] p ∈ (Ω.locals.erase x).toList,
      OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc p.1 p.2))
      ⊢@{IProp GF}
      (iprop([∗list] p ∈ (Ω.locals.erase x).toList,
        OwnLocalSlot env L Γ Γ_symB S γt γf fr' localTy? localPty? argCount F_loc dropRoot? llbcLoc p.1 p.2)) := by
    apply BigSepL.bigSepL_mono; intro _ ⟨y, s⟩ hmem
    have hmem' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
    rw [Std.ExtTreeMap.getElem?_erase] at hmem'
    by_cases hyx : y = x
    · subst hyx; simp at hmem'
    · exact OwnLocalSlot_frame env L Γ Γ_symB S γt γf localTy? localPty? argCount F_loc dropRoot? llbcLoc
        y s (hpres y hyx)
  ihave Hrest' := hrest' $$ Hrest
  dsimp only [SymState.storageLive]
  iapply (OwnLocalSlots_update_of_erased env L Γ Γ_symB S γt γf fr' localTy? localPty? argCount
    F_loc dropRoot? llbcLoc Ω (.live (.bot τ_x)) hget).1
  isplitr [Hrest']
  · iapply (OwnLocalSlot_storageLive_skip_of_bot env L Γ Γ_symB S γt γf fr' F_loc llbcLoc
      hndg hty hpty hbot hres hlay hpos hal hinb) $$ Hloc' Hown
  · iexact Hrest'

/-- `StorageDead x` (skip branch, `x = 0 ∨ x ≤ argCount`, `[P1-1]`):
    extracts `locOwn γf (.alloc id) pty (llbcLoc x) ∗ OwnValLoanFrac ... (llbcLoc x)` so `M59`
    runs `lupd_loc_stack_deinit` to reset `locOwn` to `.bot`, and closes back into `.dead τ_d`
    with `llbcLoc x = .bot`. -/
theorem OwnLocalSlots_storageDead_skip_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T))
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    {dropRoot? : Option (DropGlueRootSlotCfg env)} (llbcLoc : LocalId → LLBCVal)
    {Ω Ω' : SymState} {x : LocalId} {τ_x τ_d : SymTy} {pty : PolyTyId} {v_sym : SymVal}
    (hndg : x ≠ 1 ∨ dropRoot? = none)
    (hget : Ω.getLocal? x = some (.live v_sym))
    (hkill : Ω.killLocal x τ_d = some Ω')
    (hty : localTy? x = some τ_x) (hpty : localPty? x = some pty)
    (hskip : Bool.or (x == 0) (decide (x ≤ argCount)) = true) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
      ∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
        ⌜env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          0 < ba ∧ al.isAligned ba = true ∧
          SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        localPlace T fr x id ba rty.ty sz al ∗
        locOwn (GF := GF) γf (.alloc id) pty (llbcLoc x) ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F_loc x) v_sym τ_x (llbcLoc x) ∗
        (locOwn (GF := GF) γf (.alloc id) pty .bot -∗
          OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot?
            (fun y => if y = x then .bot else llbcLoc y) Ω') := by
  obtain ⟨v', hget', _, rfl⟩ := SymState.killLocal_spec hkill
  rw [hget] at hget'; cases hget'
  iintro Hlocs
  icases (OwnLocalSlots_focus env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot?
    llbcLoc Ω hget).mp $$ Hlocs with ⟨Hx, Hrest⟩
  rw [OwnLocalSlot_live_eq env L Γ Γ_symB S γt γf fr argCount F_loc llbcLoc hndg hty hpty v_sym]
  icases Hx with ⟨%id, %ba, %sz, %al, %rty, %hm, #Hloc, Hown, Hfrac⟩
  iexists id, ba, sz, al, rty
  isplitr; · ipureintro; exact hm
  isplitr; · iexact Hloc
  iframe Hown Hfrac
  iintro Hbot
  ihave Hrest' := erased_locals_congr_llbc env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
    F_loc dropRoot? llbcLoc Ω x .bot $$ Hrest
  iapply (OwnLocalSlots_update_of_erased env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
    F_loc dropRoot? (fun y => if y = x then .bot else llbcLoc y) Ω (.dead τ_d) hget).1
  isplitr [Hrest']
  · rw [OwnLocalSlot_dead_prealloc_eq env L Γ Γ_symB S γt γf fr F_loc
      (fun y => if y = x then .bot else llbcLoc y) hndg hty hpty hskip τ_d]
    isplitr; · ipureintro; simp
    iexists id, ba, sz, al, rty
    isplitr; · ipureintro; exact hm
    isplitr; · iexact Hloc
    iexact Hbot
  · iexact Hrest'

/-- `StorageDead x` (deinit branch, `x > argCount`): extracts `(id, ba, sz, al, rty)`
    with `localPlace` and `locOwn γf (.alloc id) pty (llbcLoc x)` for `last_storageDead_deinit`, and
    transitions `Ω` via `killLocal` to `Ω'` once `fr'` drops `x` (`fr'.locals.get ⟨mkName x⟩ = none`). -/
theorem OwnLocalSlots_storageDead_deinit_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T))
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    {dropRoot? : Option (DropGlueRootSlotCfg env)} (llbcLoc : LocalId → LLBCVal)
    {Ω Ω' : SymState} {x : LocalId} {τ_x τ_d : SymTy} {pty : PolyTyId} {v_sym : SymVal}
    (hndg : x ≠ 1 ∨ dropRoot? = none)
    (hget : Ω.getLocal? x = some (.live v_sym))
    (hkill : Ω.killLocal x τ_d = some Ω')
    (hty : localTy? x = some τ_x) (hpty : localPty? x = some pty)
    (hns : Bool.or (x == 0) (decide (x ≤ argCount)) = false) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
      ∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
        ⌜env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          0 < ba ∧ al.isAligned ba = true ∧
          SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        localPlace T fr x id ba rty.ty sz al ∗
        locOwn (GF := GF) γf (.alloc id) pty (llbcLoc x) ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F_loc x) v_sym τ_x (llbcLoc x) ∗
        (∀ fr' : StackFrame (BasicMem T),
          ⌜fr'.locals.get ⟨mkName x⟩ = none ∧ ∀ y, y ≠ x → FramePreservesLocal fr fr' y⌝ -∗
          OwnLocalSlots env L Γ Γ_symB S γt γf fr' localTy? localPty? argCount F_loc dropRoot?
            (fun y => if y = x then .bot else llbcLoc y) Ω') := by
  obtain ⟨v', hget', _, rfl⟩ := SymState.killLocal_spec hkill
  rw [hget] at hget'; cases hget'
  iintro Hlocs
  icases (OwnLocalSlots_focus env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot?
    llbcLoc Ω hget).mp $$ Hlocs with ⟨Hx, Hrest⟩
  rw [OwnLocalSlot_live_eq env L Γ Γ_symB S γt γf fr argCount F_loc llbcLoc hndg hty hpty v_sym]
  icases Hx with ⟨%id, %ba, %sz, %al, %rty, %hm, #Hloc, Hown, Hfrac⟩
  iexists id, ba, sz, al, rty
  isplitr; · ipureintro; exact hm
  isplitr; · iexact Hloc
  iframe Hown Hfrac
  iintro %fr' %⟨hnone, hpres⟩
  have hrest' : (iprop([∗list] p ∈ (Ω.locals.erase x).toList,
      OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc p.1 p.2))
      ⊢@{IProp GF}
      (iprop([∗list] p ∈ (Ω.locals.erase x).toList,
        OwnLocalSlot env L Γ Γ_symB S γt γf fr' localTy? localPty? argCount F_loc dropRoot? llbcLoc p.1 p.2)) := by
    apply BigSepL.bigSepL_mono; intro _ ⟨y, s⟩ hmem
    have hmem' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
    rw [Std.ExtTreeMap.getElem?_erase] at hmem'
    by_cases hyx : y = x
    · subst hyx; simp at hmem'
    · exact OwnLocalSlot_frame env L Γ Γ_symB S γt γf localTy? localPty? argCount F_loc dropRoot? llbcLoc
        y s (hpres y hyx)
  ihave Hrest1 := hrest' $$ Hrest
  ihave Hrest2 := erased_locals_congr_llbc env L Γ Γ_symB S γt γf fr' localTy? localPty? argCount
    F_loc dropRoot? llbcLoc Ω x .bot $$ Hrest1
  iapply (OwnLocalSlots_update_of_erased env L Γ Γ_symB S γt γf fr' localTy? localPty? argCount
    F_loc dropRoot? (fun y => if y = x then .bot else llbcLoc y) Ω (.dead τ_d) hget).1
  isplitr [Hrest2]
  · rw [OwnLocalSlot_dead_unalloc_eq env L Γ Γ_symB S γt γf fr' F_loc
      (fun y => if y = x then .bot else llbcLoc y) hndg hty hpty hns τ_d]
    ipureintro; exact ⟨by simp, hnone⟩
  · iexact Hrest2

end OwnLocalSlotsSection

/-! ## Section 4: `OwnAnonSlot` & `OwnAnonSlots` (`Ω.anons`) -/

section OwnAnonSlotsSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Detached ownership invariant for an anonymous evacuated symbolic slot `u ↦ v_sym` in `Ω.anons`,
    indexed by pure valuation map `llbcAnon : LLBC.Unnamed → LLBCVal`. -/
noncomputable def OwnAnonSlot (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (anonTy? : LLBC.Unnamed → Option SymTy)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (u : LLBC.Unnamed) (v_sym : SymVal) : IProp GF :=
  match anonTy? u with
  | some τ_a => OwnValLoanFrac env L Γ Γ_symB S γt (F_anon u) v_sym τ_a (llbcAnon u)
  | none => iprop(⌜False⌝)

theorem OwnAnonSlot_eq (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) {anonTy? : LLBC.Unnamed → Option SymTy}
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    {u : LLBC.Unnamed} {τ_a : SymTy} (hτ : anonTy? u = some τ_a) (v_sym : SymVal) :
    OwnAnonSlot env L Γ Γ_symB S γt anonTy? F_anon llbcAnon u v_sym =
      OwnValLoanFrac env L Γ Γ_symB S γt (F_anon u) v_sym τ_a (llbcAnon u) := by
  simp [OwnAnonSlot, hτ]

theorem OwnAnonSlot_congr_llbc (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (anonTy? : LLBC.Unnamed → Option SymTy)
    (F_anon : LLBC.Unnamed → BorShrFracMap) {llbcAnon₁ llbcAnon₂ : LLBC.Unnamed → LLBCVal}
    {u : LLBC.Unnamed} (v_sym : SymVal) (heq : llbcAnon₁ u = llbcAnon₂ u) :
    OwnAnonSlot env L Γ Γ_symB S γt anonTy? F_anon llbcAnon₁ u v_sym =
      OwnAnonSlot env L Γ Γ_symB S γt anonTy? F_anon llbcAnon₂ u v_sym := by
  simp only [OwnAnonSlot, heq]

theorem OwnAnonSlot_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) {anonTy₁? anonTy₂? : LLBC.Unnamed → Option SymTy}
    {F₁ F₂ : LLBC.Unnamed → BorShrFracMap} (llbcAnon : LLBC.Unnamed → LLBCVal)
    (u : LLBC.Unnamed) (v_sym : SymVal)
    (hτ : anonTy₁? u = anonTy₂? u)
    (hL : ∀ ℓ, v_sym.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ σ, v_sym.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ σ, v_sym.containsSymB σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ σ e, v_sym.containsSymB σ = true → Γ_symB₁.get? σ = some e →
      (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
      (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
        Γ₁.get? σ' = Γ₂.get? σ') ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
          e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ ℓ, (v_sym.containsLoanShr ℓ = true ∨ v_sym.containsBorrowShrRes ℓ = true) →
      S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ))
    (hF : ∀ p ℓ, (F₁ u).get? p ℓ = (F₂ u).get? p ℓ) :
    OwnAnonSlot env L₁ Γ₁ Γ_symB₁ S₁ γt anonTy₁? F₁ llbcAnon u v_sym ⊣⊢@{IProp GF}
      OwnAnonSlot env L₂ Γ₂ Γ_symB₂ S₂ γt anonTy₂? F₂ llbcAnon u v_sym := by
  unfold OwnAnonSlot; rw [← hτ]
  cases anonTy₁? u with
  | none => exact .rfl
  | some τ_a => exact OwnValLoanFrac_congr_ctx env γt hL hΓ hΓ_symB hSymB_ext hS hF

theorem OwnAnonSlot_substLoan_rename (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (u : LLBC.Unnamed) (v_sym : SymVal)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : v_sym.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ σ e, v_sym.containsSymB σ = true → Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) :
    OwnAnonSlot env L' Γ Γ_symB S γt anonTy?
        (fun w => (F_anon w).renameLoan ℓ_new ℓ_old) llbcAnon u (v_sym.substLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      OwnAnonSlot env L Γ Γ_symB S γt anonTy? F_anon llbcAnon u v_sym := by
  unfold OwnAnonSlot
  cases anonTy? u with
  | none => exact .rfl
  | some τ_a =>
    exact OwnValLoanFrac_substLoan_rename env Γ Γ_symB S γt (F_anon u) v_sym τ_a (llbcAnon u)
      ℓ_new ℓ_old hL_new hL_ne hfresh hfresh_symB

/-- Whole-state invariant for all evacuated anonymous slots `Ω.anons`. -/
noncomputable def OwnAnonSlots (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (anonTy? : LLBC.Unnamed → Option SymTy)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) : IProp GF :=
  iprop([∗list] p ∈ Ω.anons.toList,
    OwnAnonSlot env L Γ Γ_symB S γt anonTy? F_anon llbcAnon p.1 p.2)

theorem OwnAnonSlots_empty (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (anonTy? : LLBC.Unnamed → Option SymTy)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal) :
    OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon
        { locals := ∅, anons := ∅, staticLoans := ∅, abs := [] } ⊣⊢@{IProp GF} iprop(emp) := by
  unfold OwnAnonSlots; rw [cntExtTreeMap_empty_toList]; exact BigSepL.bigSepL_nil

theorem OwnAnonSlots_alloc (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (anonTy? : LLBC.Unnamed → Option SymTy)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) {u : LLBC.Unnamed} (v_sym : SymVal) (hnone : Ω.getAnon? u = none) :
    OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon (Ω.setAnon u v_sym) ⊣⊢@{IProp GF}
      OwnAnonSlot env L Γ Γ_symB S γt anonTy? F_anon llbcAnon u v_sym ∗
        OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω := by
  unfold OwnAnonSlots
  exact (osf_bigSepL_perm (osf_extTreeMap_insert_none_perm Ω.anons v_sym hnone) _).trans BigSepL.bigSepL_cons

theorem OwnAnonSlots_extract (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (anonTy? : LLBC.Unnamed → Option SymTy)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) {u : LLBC.Unnamed} {v_sym : SymVal} (hsome : Ω.getAnon? u = some v_sym) :
    OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω ⊣⊢@{IProp GF}
      OwnAnonSlot env L Γ Γ_symB S γt anonTy? F_anon llbcAnon u v_sym ∗
        OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon (Ω.eraseAnon u) := by
  unfold OwnAnonSlots
  exact (osf_bigSepL_perm (osf_extTreeMap_erase_cons_perm Ω.anons hsome) _).trans BigSepL.bigSepL_cons

private theorem erased_anons_congr_llbc (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (anonTy? : LLBC.Unnamed → Option SymTy)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) (u : LLBC.Unnamed) (v_llbc' : LLBCVal) :
    OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon (Ω.eraseAnon u) ⊢@{IProp GF}
      OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon
        (fun w => if w = u then v_llbc' else llbcAnon w) (Ω.eraseAnon u) := by
  unfold OwnAnonSlots; apply BigSepL.bigSepL_mono; intro _ ⟨w, v⟩ hmem
  have hmem' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
  dsimp only [SymState.eraseAnon] at hmem'; rw [Std.ExtTreeMap.getElem?_erase] at hmem'
  by_cases hwu : w = u
  · subst hwu; simp at hmem'
  · rw [OwnAnonSlot_congr_llbc env L Γ Γ_symB S γt anonTy? F_anon
      (llbcAnon₂ := fun z => if z = u then v_llbc' else llbcAnon z) v (by simp [hwu])]

theorem OwnAnonSlots_update (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (anonTy? : LLBC.Unnamed → Option SymTy)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) {u : LLBC.Unnamed} {v_sym : SymVal} (hsome : Ω.getAnon? u = some v_sym) :
    OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω ⊢@{IProp GF}
      OwnAnonSlot env L Γ Γ_symB S γt anonTy? F_anon llbcAnon u v_sym ∗
      (∀ (v' : SymVal) (v_llbc' : LLBCVal),
        OwnAnonSlot env L Γ Γ_symB S γt anonTy? F_anon
          (fun w => if w = u then v_llbc' else llbcAnon w) u v' -∗
        OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon
          (fun w => if w = u then v_llbc' else llbcAnon w) (Ω.setAnon u v')) := by
  refine (OwnAnonSlots_extract env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω hsome).1.trans ?_
  iintro ⟨Hu, Hrest⟩
  isplitl [Hu]; · iexact Hu
  iintro %v' %v_llbc' Hu'
  ihave Hrest' := erased_anons_congr_llbc env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω u v_llbc' $$ Hrest
  unfold OwnAnonSlots; dsimp only [SymState.setAnon, SymState.eraseAnon] at *
  have hperm := osf_extTreeMap_insert_some_perm Ω.anons v' hsome
  iapply (osf_bigSepL_perm hperm _).mpr
  iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
  iframe Hu' Hrest'

theorem OwnAnonSlots_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) {anonTy₁? anonTy₂? : LLBC.Unnamed → Option SymTy}
    {F₁ F₂ : LLBC.Unnamed → BorShrFracMap} (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState)
    (hτ : ∀ u, (Ω.getAnon? u).isSome → anonTy₁? u = anonTy₂? u)
    (hL : ∀ u v, Ω.getAnon? u = some v → ∀ ℓ, v.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ u v, Ω.getAnon? u = some v → ∀ σ, v.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ u v, Ω.getAnon? u = some v →
      ∀ σ, v.containsSymB σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ u v, Ω.getAnon? u = some v →
      ∀ σ e, v.containsSymB σ = true → Γ_symB₁.get? σ = some e →
        (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
        (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
          Γ₁.get? σ' = Γ₂.get? σ') ∧
        (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
            e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
          S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ u v, Ω.getAnon? u = some v →
      ∀ ℓ, (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ))
    (hF : ∀ u, (Ω.getAnon? u).isSome → ∀ p ℓ, (F₁ u).get? p ℓ = (F₂ u).get? p ℓ) :
    OwnAnonSlots env L₁ Γ₁ Γ_symB₁ S₁ γt anonTy₁? F₁ llbcAnon Ω ⊣⊢@{IProp GF}
      OwnAnonSlots env L₂ Γ₂ Γ_symB₂ S₂ γt anonTy₂? F₂ llbcAnon Ω := by
  unfold OwnAnonSlots
  constructor <;> apply BigSepL.bigSepL_mono <;> intro _ ⟨u, v⟩ hmem <;>
    have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem)
  · exact (OwnAnonSlot_congr_ctx env γt llbcAnon u v (hτ u (by simp [hu]))
      (hL u v hu) (hΓ u v hu) (hΓ_symB u v hu) (hSymB_ext u v hu) (hS u v hu)
      (hF u (by simp [hu]))).1
  · exact (OwnAnonSlot_congr_ctx env γt llbcAnon u v (hτ u (by simp [hu]))
      (hL u v hu) (hΓ u v hu) (hΓ_symB u v hu) (hSymB_ext u v hu) (hS u v hu)
      (hF u (by simp [hu]))).2

theorem OwnAnonSlots_substLoan_rename (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : ∀ u v, Ω.getAnon? u = some v → v.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ u v, Ω.getAnon? u = some v →
      ∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e →
        e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) :
    OwnAnonSlots env L' Γ Γ_symB S γt anonTy?
        (fun w => (F_anon w).renameLoan ℓ_new ℓ_old) llbcAnon (Ω.substLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω := by
  unfold OwnAnonSlots; simp only [SymState.substLoan]
  refine (osf_bigSepL_perm (cntExtTreeMap_map_toList_perm Ω.anons (SymVal.substLoan ℓ_new ℓ_old)) _).trans ?_
  rw [BigSepL.bigSepL_map]
  constructor <;> apply BigSepL.bigSepL_mono <;> intro _ ⟨u, v⟩ hmem <;>
    have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem)
  · exact (OwnAnonSlot_substLoan_rename env Γ Γ_symB S γt anonTy? F_anon llbcAnon u v
      ℓ_new ℓ_old hL_new hL_ne (hfresh u v hu) (hfresh_symB u v hu)).1
  · exact (OwnAnonSlot_substLoan_rename env Γ Γ_symB S γt anonTy? F_anon llbcAnon u v
      ℓ_new ℓ_old hL_new hL_ne (hfresh u v hu) (hfresh_symB u v hu)).2

end OwnAnonSlotsSection

/-! ## Section 5: `BoxDerefPtrCoherence` & Moved-Out `Box` Extraction (`M57`, `M61`) -/

section BoxDerefPtrCoherenceSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Persistent per-`Box` deref target coherence (`[G-BoxDerefPtr]` + persistent `localPlace`
    backing for every tracked `bp ∈ Ω.allBoxDerefPtrPlaces`), with zero linear duplication of
    `LLBCFrame` (`locOwn`) or heap `stackSlotTok`. -/
def boxTargetBak (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId) (Ω : SymState) (hb : SymHole) : IProp GF :=
  match hb with
  | .localHole x _ =>
    match localPty? x with
    | some pty =>
      iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
        ⌜env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al)⌝ ∗
        localPlace T fr x id ba rty.ty sz al)
    | none => iprop(⌜False⌝)
  | .anonHole u _ => iprop(⌜(Ω.getAnon? u).isSome⌝)

instance instPersistentBoxTargetBak (env : HiTypeEnv T GF Eff pc)
    (fr : StackFrame (BasicMem T)) (localPty? : LocalId → Option PolyTyId)
    (Ω : SymState) (hb : SymHole) :
    Persistent (PROP := IProp GF) (boxTargetBak env fr localPty? Ω hb) := by
  cases hb with
  | localHole x _ =>
    dsimp only [boxTargetBak]
    cases localPty? x <;> infer_instance
  | anonHole _ _ =>
    dsimp only [boxTargetBak]; infer_instance

private theorem boxTargetBak_mono (env : HiTypeEnv T GF Eff pc)
    {fr fr' : StackFrame (BasicMem T)} (localPty? : LocalId → Option PolyTyId)
    {Ω Ω' : SymState} {hb : SymHole}
    (hfr : ∀ x C, hb = .localHole x C → FramePreservesLocal fr fr' x)
    (han : ∀ u C, hb = .anonHole u C → (Ω'.getAnon? u).isSome) :
    boxTargetBak env fr localPty? Ω hb ⊢@{IProp GF}
      boxTargetBak env fr' localPty? Ω' hb := by
  cases hb with
  | anonHole u C =>
    simp only [boxTargetBak]
    iintro _; ipureintro; exact han u C rfl
  | localHole x C =>
    simp only [boxTargetBak]
    cases hpty : localPty? x with
    | none => iintro %hf; exact False.elim hf
    | some pty =>
      iintro ⟨%id, %ba, %sz, %al, %rty, %hm, #Hloc⟩
      iexists id, ba, sz, al, rty
      isplitr; · ipureintro; exact hm
      iapply (localPlace_of_framePreservesLocal (hfr x C rfl)); iexact Hloc

def BoxDerefPtrTargetCoh (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) (bp : SymPlace) : IProp GF :=
  iprop(∃ (hb : SymHole) (inner : SymVal) (p_heap : MrPlace) (inner_v : LLBCVal),
    ⌜ResolvePlace Ω bp hb ∧ hb.read? Ω = some (.box inner) ∧
      holeLLBCVal? llbcLoc llbcAnon hb = some (.box p_heap inner_v) ∧
      (∀ (h_src : SymHole) (it : SymTy),
        h_src.read? Ω = some (.boxDerefPtr bp it) →
        holeLLBCVal? llbcLoc llbcAnon h_src = some (.rawPtr p_heap.ptr))⌝ ∗
    boxTargetBak env fr localPty? Ω hb)

instance instPersistentBoxDerefPtrTargetCoh (env : HiTypeEnv T GF Eff pc)
    (fr : StackFrame (BasicMem T)) (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) (bp : SymPlace) :
    Persistent (PROP := IProp GF) (BoxDerefPtrTargetCoh env fr localPty? llbcLoc llbcAnon Ω bp) := by
  unfold BoxDerefPtrTargetCoh; infer_instance

/-- Whole-state `[G-BoxDerefPtr]` coherence (`Ω.boxDerefPtrsAlive` + persistent backing targets
    and LLBC `.rawPtr` / `.box` address coherence for all live `.boxDerefPtr bp _` values). -/
def BoxDerefPtrCoherence (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) : IProp GF :=
  iprop(⌜Ω.boxDerefPtrsAlive⌝ ∗
    [∗list] bp ∈ Ω.allBoxDerefPtrPlaces, BoxDerefPtrTargetCoh env fr localPty? llbcLoc llbcAnon Ω bp)

instance instPersistentBoxDerefPtrCoherence (env : HiTypeEnv T GF Eff pc)
    (fr : StackFrame (BasicMem T)) (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) :
    Persistent (PROP := IProp GF) (BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω) := by
  unfold BoxDerefPtrCoherence; infer_instance

theorem BoxDerefPtrCoherence_of_nil (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal) {Ω : SymState}
    (h : Ω.allBoxDerefPtrPlaces = []) :
    ⊢@{IProp GF} BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω := by
  unfold BoxDerefPtrCoherence
  isplitr; · ipureintro; exact SymState.boxDerefPtrsAlive_of_nil h
  rw [h]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial

theorem BoxDerefPtrCoherence_alive (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF} ⌜Ω.boxDerefPtrsAlive⌝ := by
  unfold BoxDerefPtrCoherence; iintro ⟨%halive, _⟩; ipureintro; exact halive

/-- Lookup `[P1-2]` coherence for any hole `h_src` with `h_src.read? Ω = some (.boxDerefPtr bp it)`:
    returns `(hb, inner, p_heap, inner_v)` with `ResolvePlace Ω bp hb`, `hb.read? Ω = some (.box inner)`,
    `holeLLBCVal? llbcLoc llbcAnon h_src = some (.rawPtr p_heap.ptr)`, and
    `holeLLBCVal? llbcLoc llbcAnon hb = some (.box p_heap inner_v)` sharing the exact `p_heap`. -/
theorem BoxDerefPtrCoherence_lookup_llbc (env : HiTypeEnv T GF Eff pc)
    (fr : StackFrame (BasicMem T)) (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState)
    {h_src : SymHole} {bp : SymPlace} {it : SymTy}
    (hread : h_src.read? Ω = some (.boxDerefPtr bp it)) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      ∃ (hb : SymHole) (inner : SymVal) (p_heap : MrPlace) (inner_v : LLBCVal),
        ⌜ResolvePlace Ω bp hb ∧ hb.read? Ω = some (.box inner) ∧
          holeLLBCVal? llbcLoc llbcAnon h_src = some (.rawPtr p_heap.ptr) ∧
          holeLLBCVal? llbcLoc llbcAnon hb = some (.box p_heap inner_v)⌝ ∗
        boxTargetBak env fr localPty? Ω hb := by
  have hmem : bp ∈ Ω.allBoxDerefPtrPlaces := SymHole.mem_allBoxDerefPtrPlaces_of_read? hread
  unfold BoxDerefPtrCoherence
  iintro ⟨_, #Hlist⟩
  icases (BigSepL.bigSepL_mem (PROP := IProp GF) hmem) $$ Hlist with #Hbp
  unfold BoxDerefPtrTargetCoh
  icases Hbp with ⟨%hb, %inner, %p_heap, %inner_v, %⟨hres, hhb, hll_hb, hraw⟩, #Hbak⟩
  iexists hb, inner, p_heap, inner_v
  isplitr; · ipureintro; exact ⟨hres, hhb, hraw h_src it hread, hll_hb⟩
  iexact Hbak

theorem BoxDerefPtrCoherence_frame (env : HiTypeEnv T GF Eff pc) {fr fr' : StackFrame (BasicMem T)}
    (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState)
    (hp : ∀ x, FramePreservesLocal fr fr' x) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr' localPty? llbcLoc llbcAnon Ω := by
  unfold BoxDerefPtrCoherence
  iintro ⟨%halive, #Hlist⟩
  isplitr; · ipureintro; exact halive
  iapply (BigSepL.bigSepL_mono ?_) $$ Hlist
  intro _ bp _
  unfold BoxDerefPtrTargetCoh
  iintro ⟨%hb, %inner, %p_heap, %inner_v, %hres, #Hhb⟩
  iexists hb, inner, p_heap, inner_v
  isplitr; · ipureintro; exact hres
  iapply (boxTargetBak_mono env localPty? (fun x _ _ => hp x) (fun u C hhb => by
    obtain ⟨_, hread, _⟩ := hres
    subst hhb
    simp only [SymHole.read?] at hread
    cases hget : Ω.getAnon? u <;> simp_all))
  iexact Hhb

private theorem boxDerefPtrPlacesInVal_plug_sub (C : SymValCtx) (v w : SymVal) :
    ∀ bp ∈ boxDerefPtrPlacesInVal (C.plug w),
      bp ∈ boxDerefPtrPlacesInVal w ∨ bp ∈ boxDerefPtrPlacesInVal (C.plug v) := by
  intro bp hmem
  induction C with
  | hole => exact Or.inl hmem
  | tuple pre C' post ih | variant _ _ _ pre C' post ih | array _ pre C' post ih | slice _ pre C' post ih =>
    simp only [SymValCtx.plug, boxDerefPtrPlacesInVal, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hmem ⊢
    rcases hmem with ⟨g, hg, hbg⟩
    rcases List.mem_append.mp hg with hp | hrest
    · exact Or.inr ⟨g, by simp [hp], hbg⟩
    · rcases List.mem_cons.mp hrest with rfl | hq
      · rcases ih hbg with hw | hold
        · exact Or.inl hw
        · exact Or.inr ⟨C'.plug v, by simp, hold⟩
      · exact Or.inr ⟨g, by simp [hq], hbg⟩
  | box C' ih | borrowMut _ C' ih | loanShr _ C' ih =>
    simp only [SymValCtx.plug, boxDerefPtrPlacesInVal] at hmem ⊢; exact ih hmem

theorem allBoxDerefPtrPlaces_write?_sub {Ω Ω' : SymState} {h : SymHole} {w : SymVal}
    (hwrite : h.write? Ω w = some Ω') :
    ∀ bp ∈ Ω'.allBoxDerefPtrPlaces, bp ∈ boxDerefPtrPlacesInVal w ∨ bp ∈ Ω.allBoxDerefPtrPlaces := by
  intro bp hmem
  cases h with
  | localHole x C =>
    simp only [SymHole.write?] at hwrite
    cases hx : Ω.getLocal? x <;> simp only [hx] at hwrite <;> try contradiction
    rename_i slot; cases slot <;> simp only at hwrite <;> try contradiction
    rename_i v_old; split at hwrite <;> try contradiction
    rename_i hex; obtain ⟨v_mid, hv_mid⟩ := Option.isSome_iff_exists.mp hex
    have hfold := SymValCtx.extract?_eq_some_iff.mp hv_mid
    injection hwrite with hEq; subst hEq
    simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap] at hmem ⊢
    rcases hmem with ⟨⟨y, s⟩, hy, hbp⟩ | ⟨⟨u, v⟩, hu, hbp⟩
    · have hy' := (SymState.setLocal Ω x (.live (C.plug w))).getLocal?_eq_some_iff_mem_toList y s |>.mpr hy
      by_cases hyx : y = x
      · subst y; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy'; subst hy'
        rcases boxDerefPtrPlacesInVal_plug_sub C v_mid w bp hbp with hw | hplug
        · exact Or.inl hw
        · rw [← hfold] at hplug
          exact Or.inr (Or.inl ⟨(x, .live v_old), (Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx, hplug⟩)
      · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy'
        exact Or.inr (Or.inl ⟨(y, s), (Ω.getLocal?_eq_some_iff_mem_toList y s).mp hy', hbp⟩)
    · exact Or.inr (Or.inr ⟨(u, v), hu, hbp⟩)
  | anonHole u C =>
    simp only [SymHole.write?] at hwrite
    cases hu : Ω.getAnon? u <;> simp only [hu] at hwrite <;> try contradiction
    rename_i v_old; split at hwrite <;> try contradiction
    rename_i hex; obtain ⟨v_mid, hv_mid⟩ := Option.isSome_iff_exists.mp hex
    have hfold := SymValCtx.extract?_eq_some_iff.mp hv_mid
    injection hwrite with hEq; subst hEq
    simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap] at hmem ⊢
    rcases hmem with ⟨⟨y, s⟩, hy, hbp⟩ | ⟨⟨u', v⟩, hu', hbp⟩
    · exact Or.inr (Or.inl ⟨(y, s), hy, hbp⟩)
    · have hu'' := (SymState.setAnon Ω u (C.plug w)).getAnon?_eq_some_iff_mem_toList u' v |>.mpr hu'
      by_cases huu : u' = u
      · subst u'; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu''; subst hu''
        rcases boxDerefPtrPlacesInVal_plug_sub C v_mid w bp hbp with hw | hplug
        · exact Or.inl hw
        · rw [← hfold] at hplug
          exact Or.inr (Or.inr ⟨(u, v_old), (Ω.getAnon?_eq_some_iff_mem_toList u _).mp hu, hplug⟩)
      · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu''
        exact Or.inr (Or.inr ⟨(u', v), (Ω.getAnon?_eq_some_iff_mem_toList u' v).mp hu'', hbp⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem osf_bigSepL_intro_of_mem {α : Type} {Φ : α → IProp GF} [∀ x, Persistent (PROP := IProp GF) (Φ x)]
    {P : IProp GF} [Persistent (PROP := IProp GF) P] :
    ∀ (l : List α), (∀ x ∈ l, P ⊢@{IProp GF} Φ x) → P ⊢@{IProp GF} ([∗list] x ∈ l, Φ x)
  | [], _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | x :: xs, h => by
    iintro #HP
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitr
    · iapply (h x (.head _)); iexact HP
    · iapply (osf_bigSepL_intro_of_mem xs (fun y hy => h y (.tail _ hy))); iexact HP

/-- General fixed-`hb` preservation lemma for `BoxDerefPtrCoherence` across state/frame/LLBC updates. -/
theorem BoxDerefPtrCoherence_of_preserve (env : HiTypeEnv T GF Eff pc)
    {fr fr' : StackFrame (BasicMem T)} (localPty? : LocalId → Option PolyTyId)
    {llbcLoc llbcLoc' : LocalId → LLBCVal} {llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal}
    {Ω Ω' : SymState}
    (halive' : Ω'.boxDerefPtrsAlive)
    (hsub : ∀ bp ∈ Ω'.allBoxDerefPtrPlaces, bp ∈ Ω.allBoxDerefPtrPlaces)
    (hpres : ∀ (bp : SymPlace) (hb : SymHole) (inner : SymVal) (p_heap : MrPlace) (inner_v : LLBCVal),
      bp ∈ Ω'.allBoxDerefPtrPlaces →
      ResolvePlace Ω bp hb → hb.read? Ω = some (.box inner) →
      holeLLBCVal? llbcLoc llbcAnon hb = some (.box p_heap inner_v) →
      (∀ h_src it, h_src.read? Ω = some (.boxDerefPtr bp it) →
        holeLLBCVal? llbcLoc llbcAnon h_src = some (.rawPtr p_heap.ptr)) →
      ∃ (inner' : SymVal) (inner_v' : LLBCVal),
        ResolvePlace Ω' bp hb ∧ hb.read? Ω' = some (.box inner') ∧
        holeLLBCVal? llbcLoc' llbcAnon' hb = some (.box p_heap inner_v') ∧
        (∀ h_src it, h_src.read? Ω' = some (.boxDerefPtr bp it) →
          holeLLBCVal? llbcLoc' llbcAnon' h_src = some (.rawPtr p_heap.ptr)) ∧
        (∀ x C, hb = .localHole x C → FramePreservesLocal fr fr' x) ∧
        (∀ u C, hb = .anonHole u C → (Ω'.getAnon? u).isSome)) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr' localPty? llbcLoc' llbcAnon' Ω' := by
  have hstep : ∀ bp ∈ Ω'.allBoxDerefPtrPlaces,
      ([∗list] q ∈ Ω.allBoxDerefPtrPlaces, BoxDerefPtrTargetCoh env fr localPty? llbcLoc llbcAnon Ω q) ⊢@{IProp GF}
        BoxDerefPtrTargetCoh env fr' localPty? llbcLoc' llbcAnon' Ω' bp := by
    intro bp hmem'
    have hmem : bp ∈ Ω.allBoxDerefPtrPlaces := hsub bp hmem'
    iintro #HL
    icases (BigSepL.bigSepL_mem (PROP := IProp GF) hmem) $$ HL with #Hbp
    unfold BoxDerefPtrTargetCoh
    icases Hbp with ⟨%hb, %inner, %p_heap, %inner_v, %⟨hres, hread, hll_hb, hraw⟩, #Hbak⟩
    obtain ⟨inner', inner_v', hres', hread', hll_hb', hraw', hfr, han⟩ :=
      hpres bp hb inner p_heap inner_v hmem' hres hread hll_hb hraw
    iexists hb, inner', p_heap, inner_v'
    isplitr; · ipureintro; exact ⟨hres', hread', hll_hb', hraw'⟩
    iapply (boxTargetBak_mono env localPty? hfr han); iexact Hbak
  unfold BoxDerefPtrCoherence
  iintro ⟨_, #Hlist⟩
  isplitr; · ipureintro; exact halive'
  iapply (osf_bigSepL_intro_of_mem Ω'.allBoxDerefPtrPlaces hstep)
  iexact Hlist

/-- Preservation of `BoxDerefPtrCoherence` across non-box writes (or mutations inside a `Box` payload). -/
theorem BoxDerefPtrCoherence_write_nonBox (env : HiTypeEnv T GF Eff pc)
    {fr fr' : StackFrame (BasicMem T)} (localPty? : LocalId → Option PolyTyId)
    {llbcLoc llbcLoc' : LocalId → LLBCVal} {llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal}
    {Ω Ω' : SymState} {h_upd : SymHole} {w : SymVal}
    (hwrite : h_upd.write? Ω w = some Ω')
    (hnobox : boxDerefPtrPlacesInVal w = [])
    (halive' : Ω'.boxDerefPtrsAlive)
    (hpres : ∀ (bp : SymPlace) (hb : SymHole) (inner : SymVal) (p_heap : MrPlace) (inner_v : LLBCVal),
      bp ∈ Ω'.allBoxDerefPtrPlaces →
      ResolvePlace Ω bp hb → hb.read? Ω = some (.box inner) →
      holeLLBCVal? llbcLoc llbcAnon hb = some (.box p_heap inner_v) →
      (∀ h_src it, h_src.read? Ω = some (.boxDerefPtr bp it) →
        holeLLBCVal? llbcLoc llbcAnon h_src = some (.rawPtr p_heap.ptr)) →
      ∃ (inner' : SymVal) (inner_v' : LLBCVal),
        ResolvePlace Ω' bp hb ∧ hb.read? Ω' = some (.box inner') ∧
        holeLLBCVal? llbcLoc' llbcAnon' hb = some (.box p_heap inner_v') ∧
        (∀ h_src it, h_src.read? Ω' = some (.boxDerefPtr bp it) →
          holeLLBCVal? llbcLoc' llbcAnon' h_src = some (.rawPtr p_heap.ptr)) ∧
        (∀ x C, hb = .localHole x C → FramePreservesLocal fr fr' x) ∧
        (∀ u C, hb = .anonHole u C → (Ω'.getAnon? u).isSome)) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr' localPty? llbcLoc' llbcAnon' Ω' := by
  refine BoxDerefPtrCoherence_of_preserve env localPty? halive' ?_ hpres
  intro bp hmem
  rcases allBoxDerefPtrPlaces_write?_sub hwrite bp hmem with hw | hold
  · rw [hnobox] at hw; cases hw
  · exact hold

/-- Preservation + insertion lemma for `BoxDerefPtrCoherence` when creating a new
    `.boxDerefPtr bp_new it_new` at `h_new` (e.g., `CastKind.Other "BoxDerefTransmute"`). -/
theorem BoxDerefPtrCoherence_insert_boxDerefPtr (env : HiTypeEnv T GF Eff pc)
    {fr fr' : StackFrame (BasicMem T)} (localPty? : LocalId → Option PolyTyId)
    {llbcLoc llbcLoc' : LocalId → LLBCVal} {llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal}
    {Ω Ω' : SymState} {h_new : SymHole} {bp_new : SymPlace} {it_new : SymTy}
    {hb_new : SymHole} {inner_new : SymVal} {p_heap_new : MrPlace} {inner_v_new : LLBCVal}
    (hwrite : h_new.write? Ω (.boxDerefPtr bp_new it_new) = some Ω')
    (halive' : Ω'.boxDerefPtrsAlive)
    (hres_new : ResolvePlace Ω' bp_new hb_new ∧ hb_new.read? Ω' = some (.box inner_new))
    (hll_hb_new : holeLLBCVal? llbcLoc' llbcAnon' hb_new = some (.box p_heap_new inner_v_new))
    (hraw_new : ∀ h_src it, h_src.read? Ω' = some (.boxDerefPtr bp_new it) →
      holeLLBCVal? llbcLoc' llbcAnon' h_src = some (.rawPtr p_heap_new.ptr))
    (hpres_old : ∀ (bp : SymPlace) (hb : SymHole) (inner : SymVal) (p_heap : MrPlace) (inner_v : LLBCVal),
      bp ∈ Ω'.allBoxDerefPtrPlaces → bp ≠ bp_new →
      ResolvePlace Ω bp hb → hb.read? Ω = some (.box inner) →
      holeLLBCVal? llbcLoc llbcAnon hb = some (.box p_heap inner_v) →
      (∀ h_src it, h_src.read? Ω = some (.boxDerefPtr bp it) →
        holeLLBCVal? llbcLoc llbcAnon h_src = some (.rawPtr p_heap.ptr)) →
      ∃ (inner' : SymVal) (inner_v' : LLBCVal),
        ResolvePlace Ω' bp hb ∧ hb.read? Ω' = some (.box inner') ∧
        holeLLBCVal? llbcLoc' llbcAnon' hb = some (.box p_heap inner_v') ∧
        (∀ h_src it, h_src.read? Ω' = some (.boxDerefPtr bp it) →
          holeLLBCVal? llbcLoc' llbcAnon' h_src = some (.rawPtr p_heap.ptr)) ∧
        (∀ x C, hb = .localHole x C → FramePreservesLocal fr fr' x) ∧
        (∀ u C, hb = .anonHole u C → (Ω'.getAnon? u).isSome)) :
    (boxTargetBak env fr' localPty? Ω' hb_new) -∗
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω -∗
      BoxDerefPtrCoherence env fr' localPty? llbcLoc' llbcAnon' Ω' := by
  have hstep : ∀ bp ∈ Ω'.allBoxDerefPtrPlaces,
      iprop(([∗list] q ∈ Ω.allBoxDerefPtrPlaces,
          BoxDerefPtrTargetCoh env fr localPty? llbcLoc llbcAnon Ω q) ∗
        boxTargetBak env fr' localPty? Ω' hb_new) ⊢@{IProp GF}
        BoxDerefPtrTargetCoh env fr' localPty? llbcLoc' llbcAnon' Ω' bp := by
    intro bp hmem'
    iintro ⟨#HL, #HBnew⟩
    rcases allBoxDerefPtrPlaces_write?_sub hwrite bp hmem' with hw | hold
    · simp only [boxDerefPtrPlacesInVal, List.mem_singleton] at hw; subst hw
      unfold BoxDerefPtrTargetCoh
      iexists hb_new, inner_new, p_heap_new, inner_v_new
      isplitr; · ipureintro; exact ⟨hres_new.1, hres_new.2, hll_hb_new, hraw_new⟩
      iexact HBnew
    · by_cases hbp : bp = bp_new
      · subst hbp
        unfold BoxDerefPtrTargetCoh
        iexists hb_new, inner_new, p_heap_new, inner_v_new
        isplitr; · ipureintro; exact ⟨hres_new.1, hres_new.2, hll_hb_new, hraw_new⟩
        iexact HBnew
      · icases (BigSepL.bigSepL_mem (PROP := IProp GF) hold) $$ HL with #Hbp
        unfold BoxDerefPtrTargetCoh
        icases Hbp with ⟨%hb, %inner, %p_heap, %inner_v, %⟨hres, hread, hll, hraw⟩, #Hbak⟩
        obtain ⟨inner', inner_v', hres', hread', hll', hraw', hfr, han⟩ :=
          hpres_old bp hb inner p_heap inner_v hmem' hbp hres hread hll hraw
        iexists hb, inner', p_heap, inner_v'
        isplitr; · ipureintro; exact ⟨hres', hread', hll', hraw'⟩
        iapply (boxTargetBak_mono env localPty? hfr han); iexact Hbak
  unfold BoxDerefPtrCoherence
  iintro #Hbak_new ⟨_, #Hlist⟩
  isplitr; · ipureintro; exact halive'
  iapply (osf_bigSepL_intro_of_mem Ω'.allBoxDerefPtrPlaces hstep)
  iframe Hlist Hbak_new

/-- Extract moved-out `Box` (`SymVal.box (.bot innerTy)`) into outer `live_place_pts (.Ptr p_heap.ptr)`,
    heap `stackSlotTok`, and uninitialized `live_place_pts_uninit` for `shallowBoxDropFnSpec` (`M61`),
    directly from `OwnValPlace` via `OwnValPlace_box_bot_iff`. -/
theorem OwnLocalBoxBot_extract_shallowDrop (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (innerTy innerTy' : SymTy) (boxPolyTy : PolyTyId) (v_llbc : LLBCVal)
    {I_T boxSem : SemTyInterp T GF pc} (br : BoxSemBridge pc I_T boxSem)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx boxPolyTy boxSem) :
    OwnValPlace env L Γ Γ_symB S γt F p (.box (.bot innerTy)) (.box innerTy') boxPolyTy v_llbc ⊢@{IProp GF}
      ∃ (p_heap : MrPlace) (bid : AllocId) (sz : Size) (al : Align),
        ⌜v_llbc = .box p_heap .bot ∧
          p_heap.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧
          0 < p_heap.ptr.thin_pointer.addr ∧
          al.isAligned p_heap.ptr.thin_pointer.addr = true ∧
          I_T.resolvedTy.ty.layout? T = some (.Sized sz al)⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr p_heap.ptr) boxSem.resolvedTy.ty ∗
        stackSlotTok T bid .Heap p_heap.ptr.thin_pointer.addr sz al ∗
        live_place_pts_uninit T pc.env p_heap (.own 1) I_T.resolvedTy.ty :=
  (OwnValPlace_box_bot_iff env L Γ Γ_symB S γt F p innerTy innerTy' boxPolyTy v_llbc br hcoh).1

end BoxDerefPtrCoherenceSection

/-! ## Section 6: `lupd_local_ownValPlace_acc` & Re-Entrant Place Accessors -/

section LocalOwnValPlaceAccessors

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Context-flexible re-entrant `LUpd1` accessor for a single `.live v_sym` local slot (`x ≠ 1` or
    `dropRoot? = none`): checks out `(id, ba, sz, al, rty)` at `llbcLoc x` with
    `OwnValPlace env L Γ Γ_symB S γt (F_loc x) (stackPlace id ba) v_sym τ_x pty (llbcLoc x)`
    and returns a closing wand updating `llbcLoc` at `x` to `v_llbc'`. -/
theorem lupd_local_ownValPlace_acc_ctx (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T))
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    {dropRoot? : Option (DropGlueRootSlotCfg env)} (llbcLoc : LocalId → LLBCVal)
    {E F : CoPset} {x : LocalId} {v_sym : SymVal} {τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ dropRoot? = none)
    (hty : localTy? x = some τ_x) (hpty : localPty? x = some pty) :
    OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc x (.live v_sym) ⊢@{IProp GF}
      LUpd1 env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          alloc_info (T := T) id .Stack ba sz al ∗
          OwnValPlace env L Γ Γ_symB S γt (F_loc x) (stackPlace id ba) v_sym τ_x pty (llbcLoc x) ∗
          (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
             (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
             (fr' : StackFrame (BasicMem T)) (F_loc' : LocalId → BorShrFracMap)
             (v_sym' : SymVal) (v_llbc' : LLBCVal) (E' F' : CoPset),
            ⌜FramePreservesLocal fr fr' x⌝ -∗
            OwnValPlace env L' Γ' Γ_symB' S' γt (F_loc' x) (stackPlace id ba) v_sym' τ_x pty v_llbc' -∗
            LUpd1 env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlot env L' Γ' Γ_symB' S' γt γf fr' localTy? localPty? argCount
                F_loc' dropRoot? (fun y => if y = x then v_llbc' else llbcLoc y) x (.live v_sym'))))) := by
  rw [OwnLocalSlot_live_eq env L Γ Γ_symB S γt γf fr argCount F_loc llbcLoc hndg hty hpty v_sym]
  iintro ⟨%id, %ba, %sz, %al, %rty, %⟨hres, hlay, hpos, hal, hinb⟩, #Hloc, Hown, Hfrac⟩
  ihave Hacc := lupd_loc_stack_acc_reentrant env.hκ.toInstCtx γt γf id pty (llbcLoc x) $$ Hown
  iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [Hfrac] Hacc
  iintro ⟨%ba', %sz', %al', %rty', %hmeta', #Hinfo, Hval, Hclose⟩
  icases localPlace_agree_alloc_info $$ Hloc Hinfo with %⟨hba, hsz, hal'⟩
  subst ba' sz' al'
  have hrty_eq : rty' = rty := Except.ok.inj (hmeta'.1.symm.trans hres)
  subst rty'
  iexists id, ba, sz, al, rty
  isplitr; · ipureintro; exact ⟨hres, hlay, hpos, hal, hinb⟩
  isplitr; · iexact Hloc
  isplitr; · iexact Hinfo
  isplitl [Hfrac Hval]
  · unfold OwnValPlace; iframe Hfrac Hval
  · iintro %L' %Γ' %Γ_symB' %S' %fr' %F_loc' %v_sym' %v_llbc' %E' %F' %hpres Hvp'
    unfold OwnValPlace
    icases Hvp' with ⟨Hfrac', Hval'⟩
    ihave Hcl := Hclose $$ %v_llbc' %E' %F' Hval'
    iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [Hfrac'] Hcl
    iintro Hown'
    rw [OwnLocalSlot_live_eq env L' Γ' Γ_symB' S' γt γf fr' argCount F_loc'
      (fun y => if y = x then v_llbc' else llbcLoc y) hndg hty hpty v_sym']
    simp only [↓reduceIte]
    iexists id, ba, sz, al, rty
    isplitr; · ipureintro; exact ⟨hres, hlay, hpos, hal, hinb⟩
    isplitr; · iapply (localPlace_of_framePreservesLocal hpres); iexact Hloc
    iframe Hown' Hfrac'

/-- Fixed-context re-entrant `LUpd1` accessor `lupd_local_ownValPlace_acc`:
    opens `OwnLocalSlot` into `OwnValPlace` at `llbcLoc x` and closes back into `OwnLocalSlot`
    at updated `(v_sym', v_llbc')`. -/
theorem lupd_local_ownValPlace_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T))
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    {dropRoot? : Option (DropGlueRootSlotCfg env)} (llbcLoc : LocalId → LLBCVal)
    {E F : CoPset} {x : LocalId} {v_sym : SymVal} {τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ dropRoot? = none)
    (hty : localTy? x = some τ_x) (hpty : localPty? x = some pty) :
    OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc x (.live v_sym) ⊢@{IProp GF}
      LUpd1 env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          alloc_info (T := T) id .Stack ba sz al ∗
          OwnValPlace env L Γ Γ_symB S γt (F_loc x) (stackPlace id ba) v_sym τ_x pty (llbcLoc x) ∗
          (∀ (v_sym' : SymVal) (v_llbc' : LLBCVal) (E' F' : CoPset),
            OwnValPlace env L Γ Γ_symB S γt (F_loc x) (stackPlace id ba) v_sym' τ_x pty v_llbc' -∗
            LUpd1 env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
                F_loc dropRoot? (fun y => if y = x then v_llbc' else llbcLoc y) x (.live v_sym'))))) := by
  iintro Hslot
  ihave Hupd := lupd_local_ownValPlace_acc_ctx env L Γ Γ_symB S γt γf fr F_loc llbcLoc (E := E) (F := F)
    hndg hty hpty $$ Hslot
  iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [] Hupd
  iintro ⟨%id, %ba, %sz, %al, %rty, %hm, #Hloc, #Hinfo, Hvp, Hclose⟩
  iexists id, ba, sz, al, rty
  isplitr; · ipureintro; exact hm
  isplitr; · iexact Hloc
  isplitr; · iexact Hinfo
  iframe Hvp
  iintro %v_sym' %v_llbc' %E' %F' Hvp'
  iapply Hclose $$ %L %Γ %Γ_symB %S %fr %F_loc %v_sym' %v_llbc' %E' %F' [] Hvp'
  ipureintro; exact ⟨rfl, rfl⟩

/-- Whole-frame re-entrant `LUpd1` accessor focusing local `x` inside `OwnLocalSlots` (`Ω.getLocal? x = some (.live v_sym)`),
    returning `OwnValPlace` at `llbcLoc x` and a closing wand back to `OwnLocalSlots ... (Ω.setLocal x (.live v_sym'))`. -/
theorem lupd_locals_ownValPlace_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T))
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    {dropRoot? : Option (DropGlueRootSlotCfg env)} (llbcLoc : LocalId → LLBCVal) {E F : CoPset}
    (Ω : SymState) {x : LocalId} {v_sym : SymVal} {τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ dropRoot? = none)
    (hget : Ω.getLocal? x = some (.live v_sym))
    (hty : localTy? x = some τ_x) (hpty : localPty? x = some pty) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
      LUpd1 env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          alloc_info (T := T) id .Stack ba sz al ∗
          OwnValPlace env L Γ Γ_symB S γt (F_loc x) (stackPlace id ba) v_sym τ_x pty (llbcLoc x) ∗
          (∀ (v_sym' : SymVal) (v_llbc' : LLBCVal) (E' F' : CoPset),
            OwnValPlace env L Γ Γ_symB S γt (F_loc x) (stackPlace id ba) v_sym' τ_x pty v_llbc' -∗
            LUpd1 env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
                F_loc dropRoot? (fun y => if y = x then v_llbc' else llbcLoc y)
                (Ω.setLocal x (.live v_sym')))))) := by
  iintro Hlocs
  icases (OwnLocalSlots_update env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot?
    llbcLoc Ω hget) $$ Hlocs with ⟨Hx, Hclose_locs⟩
  ihave Hupd := lupd_local_ownValPlace_acc env L Γ Γ_symB S γt γf fr F_loc llbcLoc (E := E) (F := F)
    hndg hty hpty $$ Hx
  iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [Hclose_locs] Hupd
  iintro ⟨%id, %ba, %sz, %al, %rty, %hm, #Hloc, #Hinfo, Hvp, Hclose⟩
  iexists id, ba, sz, al, rty
  isplitr; · ipureintro; exact hm
  isplitr; · iexact Hloc
  isplitr; · iexact Hinfo
  iframe Hvp
  iintro %v_sym' %v_llbc' %E' %F' Hvp'
  ihave Hcl := Hclose $$ %v_sym' %v_llbc' %E' %F' Hvp'
  iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [Hclose_locs] Hcl
  iintro Hx'
  iapply Hclose_locs $$ %(.live v_sym') %v_llbc' Hx'

/-- Whole-frame re-entrant `LUpd1` accessor focusing `x = 1` inside `OwnLocalSlots` when
    `dropRoot? = some cfg` (`M65`), via `lupd_dropGlueRootSlot_acc`. -/
theorem lupd_locals_dropGlueRootSlot_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T))
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    (cfg : DropGlueRootSlotCfg env) (llbcLoc : LocalId → LLBCVal) {E F : CoPset}
    (Ω : SymState) {ℓ : LLBC.Loan} {v_in : SymVal}
    (hget : Ω.getLocal? 1 = some (.live (.borrowMut ℓ v_in))) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc (some cfg) llbcLoc Ω ⊢@{IProp GF}
      LUpd1 env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id₁ : AllocId) (ba₁ : Address) (sz₁ : Size) (al₁ : Align) (rty₁ : ResolvedTy),
          ⌜ℓ = cfg.ptrLoan ∧ llbcLoc 1 = .rawPtr cfg.p_target.ptr ∧
            env.hκ.toInstCtx.resolvePoly? cfg.rawPtrPty false 64 = .ok rty₁ ∧
            rty₁.ty.layout? T = some (.Sized sz₁ al₁) ∧ rty₁.ty = .Ptr (.Raw cfg.ptrMk) ∧
            0 < ba₁ ∧ al₁.isAligned ba₁ = true ∧
            SpecInt.inBounds (ba₁ + sz₁.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr 1 id₁ ba₁ rty₁.ty sz₁ al₁ ∗
          alloc_info (T := T) id₁ .Stack ba₁ sz₁ al₁ ∗
          ownValPlace env.hκ.toInstCtx γt (stackPlace id₁ ba₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr) ∗
          (L cfg.ptrLoan ↦addr cfg.p_target) ∗
          (∃ v_in_llbc : LLBCVal,
            cfg.H_ty.semInterp.ownPlace γt cfg.p_target v_in_llbc ∗
            OwnValLoanFrac env L Γ Γ_symB S γt (F_loc 1).atInner v_in cfg.innerSymTy v_in_llbc) ∗
          (∀ (v_in' : SymVal) (v_in_llbc' : LLBCVal) (E' F' : CoPset),
            ownValPlace env.hκ.toInstCtx γt (stackPlace id₁ ba₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr) -∗
            cfg.H_ty.semInterp.ownPlace γt cfg.p_target v_in_llbc' -∗
            OwnValLoanFrac env L Γ Γ_symB S γt (F_loc 1).atInner v_in' cfg.innerSymTy v_in_llbc' -∗
            LUpd1 env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
                F_loc (some cfg) llbcLoc (Ω.setLocal 1 (.live (.borrowMut cfg.ptrLoan v_in'))))))) := by
  iintro Hlocs
  icases (OwnLocalSlots_update env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc (some cfg)
    llbcLoc Ω hget) $$ Hlocs with ⟨Hx, Hclose_locs⟩
  rw [OwnLocalSlot_dropRoot_eq]
  icases Hx with ⟨%hll1, Hdg⟩
  ihave Hupd := lupd_dropGlueRootSlot_acc env L Γ Γ_symB S γt γf fr (F_loc 1) cfg (E := E) (F := F) $$ Hdg
  iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [Hclose_locs] Hupd
  iintro ⟨%id₁, %ba₁, %sz₁, %al₁, %rty₁, %hm, #Hloc, #Hinfo, Hval, #Haddr, Htarget, Hclose⟩
  iexists id₁, ba₁, sz₁, al₁, rty₁
  isplitr; · ipureintro; exact ⟨hm.1, hll1, hm.2⟩
  isplitr; · iexact Hloc
  isplitr; · iexact Hinfo
  isplitl [Hval]; · iexact Hval
  isplitr; · iexact Haddr
  isplitl [Htarget]; · iexact Htarget
  iintro %v_in' %v_in_llbc' %E' %F' Hval' Hin' Hfrac'
  ihave Hcl := Hclose $$ %L %Γ %Γ_symB %S %fr %(F_loc 1) %v_in' %v_in_llbc' %E' %F' [] Hval' Hin' Hfrac'
  · ipureintro; exact ⟨rfl, ⟨rfl, rfl⟩⟩
  iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [Hclose_locs] Hcl
  iintro Hdg'
  have hll_upd : (fun y : LocalId => if y = 1 then LLBCVal.rawPtr cfg.p_target.ptr else llbcLoc y) = llbcLoc := by
    funext y; by_cases hy : y = 1
    · subst hy; simp [hll1]
    · simp [hy]
  iapply (by rw [hll_upd] :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc (some cfg)
      (fun y => if y = 1 then LLBCVal.rawPtr cfg.p_target.ptr else llbcLoc y)
      (Ω.setLocal 1 (.live (.borrowMut cfg.ptrLoan v_in'))) ⊢@{IProp GF}
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc (some cfg)
      llbcLoc (Ω.setLocal 1 (.live (.borrowMut cfg.ptrLoan v_in'))))
  iapply Hclose_locs $$ %(.live (.borrowMut cfg.ptrLoan v_in')) %(.rawPtr cfg.p_target.ptr)
  rw [hll_upd, OwnLocalSlot_dropRoot_eq]
  isplitr; · ipureintro; exact hll1
  iexact Hdg'

end LocalOwnValPlaceAccessors

/-! ## Section 7: Silent Kernel Sanity Canaries (`0` Banned Tokens) -/

section SurfaceCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap) (llbcLoc : LocalId → LLBCVal)
    (Ω : SymState) (x : LocalId) (v_sym : SymVal) (τ_x : SymTy) (pty : PolyTyId)
    (hget : Ω.getLocal? x = some (.live v_sym))
    (hty : localTy? x = some τ_x) (hpty : localPty? x = some pty) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc none llbcLoc Ω ⊢@{IProp GF}
      LUpd1 env.hκ.toInstCtx γt γf ⊤ ⊤
        (iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          alloc_info (T := T) id .Stack ba sz al ∗
          OwnValPlace env L Γ Γ_symB S γt (F_loc x) (stackPlace id ba) v_sym τ_x pty (llbcLoc x) ∗
          (∀ (v_sym' : SymVal) (v_llbc' : LLBCVal) (E' F' : CoPset),
            OwnValPlace env L Γ Γ_symB S γt (F_loc x) (stackPlace id ba) v_sym' τ_x pty v_llbc' -∗
            LUpd1 env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
                F_loc none (fun y => if y = x then v_llbc' else llbcLoc y) (Ω.setLocal x (.live v_sym')))))) :=
  lupd_locals_ownValPlace_acc env L Γ Γ_symB S γt γf fr F_loc llbcLoc Ω (Or.inr rfl) hget hty hpty

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (F_1 : BorShrFracMap)
    (cfg : DropGlueRootSlotCfg env) (ty_b : SymTy) :
    DropGlueRootSlot env L Γ Γ_symB S γt γf fr F_1 cfg (.live (.borrowMut cfg.ptrLoan (.bot ty_b))) ⊢@{IProp GF}
      (∃ (id₁ : AllocId) (ba₁ : Address) (sz₁ : Size) (al₁ : Align) (rty₁ : ResolvedTy),
        ⌜env.hκ.toInstCtx.resolvePoly? cfg.rawPtrPty false 64 = .ok rty₁ ∧
          rty₁.ty.layout? T = some (.Sized sz₁ al₁) ∧ rty₁.ty = .Ptr (.Raw cfg.ptrMk) ∧
          0 < ba₁ ∧ al₁.isAligned ba₁ = true ∧
          SpecInt.inBounds (ba₁ + sz₁.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        localPlace T fr 1 id₁ ba₁ rty₁.ty sz₁ al₁ ∗
        locOwn (GF := GF) γf (.alloc id₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr)) ∗
      (L cfg.ptrLoan ↦addr cfg.p_target) ∗
      ⌜cfg.ptrLoan = cfg.ptrLoan⌝ ∗
      cfg.H_ty.deinitPlace cfg.p_target :=
  DropGlueRootSlot_extract_final_deinit env L Γ Γ_symB S γt γf fr F_1 cfg cfg.ptrLoan ty_b

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) (u : LLBC.Unnamed) (v_sym : SymVal)
    (hsome : Ω.getAnon? u = some v_sym) :
    OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω ⊢@{IProp GF}
      OwnAnonSlot env L Γ Γ_symB S γt anonTy? F_anon llbcAnon u v_sym ∗
      (∀ (v' : SymVal) (v_llbc' : LLBCVal),
        OwnAnonSlot env L Γ Γ_symB S γt anonTy? F_anon
          (fun w => if w = u then v_llbc' else llbcAnon w) u v' -∗
        OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon
          (fun w => if w = u then v_llbc' else llbcAnon w) (Ω.setAnon u v')) :=
  OwnAnonSlots_update env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω hsome

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) {L L' : LLBC.Loan → LLBC.Loan}
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (llbcAnon : LLBC.Unnamed → LLBCVal) (Ω : SymState) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : ∀ u v, Ω.getAnon? u = some v → v.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ u v, Ω.getAnon? u = some v →
      ∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e →
        e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) :
    OwnAnonSlots env L' Γ Γ_symB S γt anonTy?
        (fun w => (F_anon w).renameLoan ℓ_new ℓ_old) llbcAnon (Ω.substLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω :=
  OwnAnonSlots_substLoan_rename env Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω ℓ_new ℓ_old
    hL_new hL_ne hfresh hfresh_symB

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal) :
    ⊢@{IProp GF} BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon SymState.empty :=
  BoxDerefPtrCoherence_of_nil env fr localPty? llbcLoc llbcAnon
    (by simp [SymState.allBoxDerefPtrPlaces, SymState.empty])

end SurfaceCanaries

end Aeneas.IrisWP
